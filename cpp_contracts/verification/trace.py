"""Generate AnTT certificates for total finite edge-labelled transition systems."""

from dataclasses import dataclass

from .finite import check_leads_to

# User strings never enter AnTT. Use distinct synthetic keys to pad terminal
# states and to align abstract time with concrete internal ticks.
_DONE = object()
_VISIBLE = object()


class TransferFailure(ValueError):
    def __init__(self, stage, reason, witness=None):
        super().__init__(reason)
        self.stage = stage
        self.witness = witness


@dataclass
class Graph:
    side: str
    states: dict
    edges: dict
    justice: dict

    @classmethod
    def total(cls, side, system):
        states = {s: f"{side}s{i}" for i, s in enumerate(system["states"])}
        edges = {k: (v["from"], v["event"], v["to"]) for k, v in sorted(system["transitions"].items())}
        stops = {(_DONE, s): (s, _DONE, s) for s in sorted(system["terminal"])}
        edges.update(stops)
        justice = {k: set(v) | stops.keys() for k, v in sorted(system["fairness"].items())}
        if side == "a":
            edges.update({(None, s): (s, None, s) for s in states})
            justice[_VISIBLE] = {k for k, (_, event, _) in edges.items() if event is not None}
        return cls(side, states, edges, justice)

    def label(self, index):
        return f"{self.side}j{index}"

    def arguments(self):
        s = self.side
        args = f"(x : ℕ → {s}Edge) → (link : Linked {s}src {s}dst x)"
        return args + "".join(f" → (f{i} : Often x {self.label(i)})" for i in range(len(self.justice)))

    def params(self):
        return "x link" + "".join(f" f{i}" for i in range(len(self.justice)))


def _fair_paths(graph, spec, trigger, target, omitted=()):
    # None is reserved for the implicit terminal self-loop in reported traces.
    edges = [(s, k if type(k) is str else None, t) for k, (s, _, t) in graph.edges.items()]
    closure = dict(status="closed", states=list(graph.states), initial=spec["concrete"]["initial"],
                   transitions=edges)
    justice = {name: lambda s, e, t, fair=fair: e is None or e in fair
               for name, fair in graph.justice.items() if name not in omitted}
    return check_leads_to(closure, trigger, target, justice)


def check_concrete_progress(spec, claim, *, omit=()):
    """Search the concrete graph for a fair violating lasso, optionally dropping justice sets.

    This diagnostic does not establish simulation or source correspondence.
    """
    graph = Graph.total("c", spec["concrete"])
    goal = spec["claims"][claim]
    if goal["kind"] != "progress" or not set(omit) <= graph.justice.keys():
        raise ValueError("expected a progress claim and known concrete fairness names")
    alpha = spec["abstraction"]
    return _fair_paths(graph, spec, lambda s: alpha[s] in goal["trigger"],
                       lambda s: alpha[s] in goal["outcome"], omit)


def _check_feasibility(graph, spec):
    """Check viability independently of proof search, including after any prefix."""
    check = _fair_paths(graph, spec, lambda s: True, lambda s: True)
    if check["status"] != "checked":
        raise TransferFailure("fair-continuation", check["reason"])
    for name, claim in spec["claims"].items():
        if not any(spec["abstraction"][s] in claim["trigger"] for s in graph.states):
            raise TransferFailure("reachability", "unreachable trigger", name)


def _projection(c, a, spec):
    alpha = spec["abstraction"]
    concrete, abstract = spec["concrete"], spec["abstract"]
    if alpha[concrete["initial"]] != abstract["initial"]:
        raise TransferFailure("initial", "initial states disagree")
    for s, target in alpha.items():
        if concrete["terminal"].get(s) != abstract["terminal"].get(target):
            raise TransferFailure("terminal", "terminal results disagree", s)
    by_step = {}
    for k, step in a.edges.items():
        if step in by_step:
            raise TransferFailure("simulation", "ambiguous abstract edges with identical observations")
        by_step[step] = k
    projected = {}
    for k, (src, event, dst) in c.edges.items():
        step = (alpha[src], event, alpha[dst])
        if step not in by_step:
            raise TransferFailure("simulation", "no matching abstract transition", k)
        projected[k] = by_step[step]
    return projected


def _layers(g, goal, required, stage, *, unconditional=False):
    """Find regions whose every exit reaches an earlier layer.

    Within a layer take the greatest region closed under non-justice edges
    outside the previous layer. A recurrent justice edge forces eventual
    exit. With every edge marked, the layer number itself strictly decreases
    on non-goal edges.
    """
    previous = set()
    choices = [(None, g.edges.keys())]
    if not unconditional:
        choices.extend(enumerate(g.justice.values()))
    while not required <= previous:
        for index, fair in choices:
            region = set(g.states)
            while True:
                bad = {src for k, (src, _, dst) in g.edges.items()
                       if k not in goal and dst not in previous and (k in fair or dst not in region)}
                if not bad & region:
                    break
                region -= bad
            if region > previous:
                yield index, previous, region
                previous = region
                break
        else:
            raise TransferFailure(stage, "no progress certificate", sorted(required - previous))


class _Proof:
    def __init__(self):
        self.lines = ["""pub mod Temporal
pub mod Transfer
from Prim.Native.Nat use ℕ, suc, zero
from std.Bool use Bool, So, false, true, false≢true
from std.Path use ◌≡◌, refl, sym, ap, ◌∙◌, subst
from transfer.Temporal use Leads, Eventually, now
from transfer.Transfer use Linked, Often, Exit, arrived, advance, remain, grow"""]
        self.results = {}

    def result(self, name, signature, body):
        self.results[name] = signature
        self.lines.extend((f"pub {name} : {signature}", body))

    def render(self, theorem):
        types = " →\n    ".join(f"({sig})" for sig in self.results.values())
        self.lines.extend(("pub data Certificate : Type 0 where",
                           f"  certify : {types} → Certificate",
                           f"pub {theorem} : Certificate",
                           f"{theorem} = certify " + " ".join(self.results)))
        for kernel in ("new", "proved"):
            self.lines.extend((f"pub {theorem}_{kernel} : Certificate", f"{theorem}_{kernel} = {theorem}"))
        return "\n".join(self.lines) + "\n"

    def table(self, name, domain, codomain, labels, value):
        self.lines.append(f"abbrev pub {name} : {domain} → {codomain}")
        self.lines.extend(f"{name} {label} = {value(k)}" for k, label in labels.items())

    def predicate(self, name, domain, labels, members):
        self.table(name, domain, "Bool", labels, lambda k: "true" if k in members else "false")

    def graph(self, graph, system, events, terminals):
        s = graph.side
        edge = {k: f"{s}e{i}" for i, k in enumerate(graph.edges)}
        for name, labels in ((s+"State", graph.states), (s+"Edge", edge)):
            self.lines.append(f"pub data {name} : Type 0 where\n  {' '.join(labels.values())} : {name}")
        self.table(s+"src", s+"Edge", s+"State", edge, lambda k: graph.states[graph.edges[k][0]])
        self.table(s+"dst", s+"Edge", s+"State", edge, lambda k: graph.states[graph.edges[k][2]])
        self.table(s+"event", s+"Edge", "ℕ", edge, lambda k: events[graph.edges[k][1]])
        self.table(s+"result", s+"State", "ℕ", graph.states, lambda k: terminals[system["terminal"].get(k)])
        for i, fair in enumerate(graph.justice.values()):
            self.predicate(graph.label(i), s+"Edge", edge, fair)
        return edge

    def progress(self, g, edge, name, goal, required, stage, *, unconditional=False):
        """Produce a Leads proof from the last layer to the given edge predicate."""
        s = g.side
        start = f"{name}r0"
        self.lines.append(f"abbrev {start} : {s}State → Bool\n{start} u = false")
        self.lines.append(f"abbrev {name}all : {s}Edge → Bool\n{name}all e = true")
        previous_proof = "(λ t p. absurd (false≢true p))"
        for n, (index, previous, region) in enumerate(
                _layers(g, goal, required, stage, unconditional=unconditional), 1):
            justice = g.label(index) if index is not None else name+"all"
            current = f"{name}r{n}"
            self.predicate(current, s+"State", g.states, region)
            rule = f"{name}rule{n}"
            self.lines.append(f"pub {rule} : (e : {s}Edge) → So ({current} ({s}src e)) → "
                              f"Exit ({name} e) ({start} ({s}dst e)) ({current} ({s}dst e)) ({justice} e)")
            for k, (src, _, dst) in g.edges.items():
                if src not in region:
                    body = "absurd (false≢true p)"
                elif k in goal:
                    body = "arrived refl"
                elif dst in previous:
                    body = "advance refl"
                else:
                    body = "remain refl false≢true"
                self.lines.append(f"{rule} {edge[k]} p = {body}")
            fair = f"f{index}" if index is not None else "(λ t. now refl)"
            lemma = f"{name}layer{n}"
            args = (f"(x : ℕ → {s}Edge) → (link : Linked {s}src {s}dst x)" if unconditional else g.arguments())
            params = "x link" if unconditional else g.params()
            self.lines.append(f"pub {lemma} : {args} → Leads (λ t. So ({current} ({s}src (x t)))) "
                              f"(λ t. So ({name} (x t)))")
            self.lines.append(f"{lemma} {params} = grow {s}src {s}dst {name} {justice} {start} "
                              f"{current} {rule} x link {previous_proof} {fair}")
            previous_proof = f"({lemma} {params})"
            start = current
        return start, previous_proof

    def simulation(self, c, a, spec, projected):
        concrete, abstract = spec["concrete"], spec["abstract"]
        events = {None: 0, _DONE: 1}
        terminals = {None: 0}
        for _, event, _ in a.edges.values():
            events.setdefault(event, len(events))
        for label in sorted(abstract["terminal"].values()):
            terminals.setdefault(label, len(terminals))
        ce = self.graph(c, concrete, events, terminals)
        ae = self.graph(a, abstract, events, terminals)
        self.table("alpha", "cState", "aState", c.states, lambda s: a.states[spec["abstraction"][s]])
        self.table("project", "cEdge", "aEdge", ce, lambda k: ae[projected[k]])
        self.result("init", f"alpha {c.states[concrete['initial']]} ≡ {a.states[abstract['initial']]}",
                    "init = refl")
        self.result("terminal", "(s : cState) → cresult s ≡ aresult (alpha s)",
                    "\n".join(f"terminal {s} = refl" for s in c.states.values()))
        for field in ("src", "dst", "event"):
            left = "cevent e" if field == "event" else f"alpha (c{field} e)"
            self.result("sim_"+field, f"(e : cEdge) → {left} ≡ a{field} (project e)",
                        "\n".join(f"sim_{field} {e} = refl" for e in ce.values()))
        self.result("mapped", "(x : ℕ → cEdge) → Linked csrc cdst x → Linked asrc adst (λ t. project (x t))",
                    "mapped x link t = sym (sim_dst (x t)) ∙ ap alpha (link t) ∙ sim_src (x (suc t))")
        return ce, ae

    def fairness(self, c, ce, a, projected):
        passed = {}
        # Prove recurrence of visible events without any fairness assumptions.
        for i in reversed(range(len(a.justice))):
            key = list(a.justice)[i]
            silent = key is _VISIBLE
            name = f"hit{i}"
            self.lines.append(f"abbrev {name} : cEdge → Bool\n{name} e = {a.label(i)} (project e)")
            goal = {k for k, p in projected.items() if p in a.justice[key]}
            region, proof = self.progress(c, ce, name, goal, c.states.keys(),
                                          "internal-progress" if silent else "fairness-projection",
                                          unconditional=silent)
            self.lines.append(f"pub all{i} : (s : cState) → So ({region} s)")
            self.lines.extend(f"all{i} {s} = refl" for s in c.states.values())
            args = "(x : ℕ → cEdge) → Linked csrc cdst x" if silent else c.arguments()
            params = "x link" if silent else c.params()
            self.result(f"fair{i}", f"{args} → Often (λ t. project (x t)) {a.label(i)}",
                        f"fair{i} {params} t = {proof} t (all{i} (csrc (x t)))")
            passed[i] = f"(fair{i} {params})"
        return " ".join(passed[i] for i in range(len(passed)))

    def claim(self, i, claim, c, a, ae, alpha, passed):
        pre, post, goal = f"pre{i}", f"post{i}", f"goal{i}"
        self.predicate(pre, "aState", a.states, claim["trigger"])
        self.predicate(post, "aState", a.states, claim["outcome"])
        if claim["kind"] != "progress":
            signature = f"(s : cState) → So ({pre} (alpha s)) → So ({post} (alpha s))"
            lines = []
            for k, s in c.states.items():
                body = "refl" if alpha[k] in claim["trigger"] else "absurd (false≢true p)"
                lines.append(f"invariant{i} {s} p = {body}")
            self.result(f"invariant{i}", signature, "\n".join(lines))
            return
        self.lines.append(f"abbrev {goal} : aEdge → Bool\n{goal} e = {post} (asrc e)")
        target = {k for k, (s, _, _) in a.edges.items() if s in claim["outcome"]}
        region, proof = self.progress(a, ae, goal, target, set(claim["trigger"]), "abstract-progress")
        self.lines.append(f"pub trigger{i} : (s : aState) → So ({pre} s) → So ({region} s)")
        for k, s in a.states.items():
            body = "refl" if k in claim["trigger"] else "absurd (false≢true p)"
            self.lines.append(f"trigger{i} {s} p = {body}")
        self.result(f"model{i}", f"{a.arguments()} → Leads (λ t. So ({pre} (asrc (x t)))) "
                    f"(λ t. So ({post} (asrc (x t))))",
                    f"model{i} {a.params()} t p = {proof} t (trigger{i} (asrc (x t)) p)")
        self.result(f"conclusion{i}", f"{c.arguments()} → Leads (λ t. So ({pre} (alpha (csrc (x t))))) "
                    f"(λ t. So ({post} (alpha (csrc (x t)))))",
                    f"conclusion{i} {c.params()} = subst "
                    f"(λ (y : ℕ → aState). Leads (λ t. So ({pre} (y t))) (λ t. So ({post} (y t)))) "
                    f"(λ j t. sym (sim_src (x t)) j) "
                    f"(model{i} (λ t. project (x t)) (mapped x link) {passed})")


def generate_transfer(spec, theorem):
    c = Graph.total("c", spec["concrete"])
    a = Graph.total("a", spec["abstract"])
    projected = _projection(c, a, spec)
    _check_feasibility(c, spec)
    proof = _Proof()
    ce, ae = proof.simulation(c, a, spec, projected)
    passed = proof.fairness(c, ce, a, projected)
    for i, (_, claim) in enumerate(sorted(spec["claims"].items())):
        proof.claim(i, claim, c, a, ae, spec["abstraction"], passed)
    return proof.render(theorem)
