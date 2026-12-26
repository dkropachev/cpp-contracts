#include "seastar_like.hh"

using namespace seastar_like;

struct dummy_service {
    unsigned long id = 7;
};

struct service_reader {
    unsigned long operator()(dummy_service& s) const noexcept { return s.id; }
};

struct noop_cleanup {
    void operator()() const noexcept {}
};

struct concrete_continuation final : continuation_base {
    unsigned long ran = 0;
    void run_and_dispose() noexcept override { ran = 1; }
};

unsigned long sample_cb_target() { return 42; }

unsigned long exercise_templates(unsigned long x) {
    basic_semaphore<default_exception_factory, steady_clock> sem(x);
    sem.signal(1);
    future<unsigned long> fut;
    promise<unsigned long> prom(&fut);
    prom.set_value(sem.available_units());
    dummy_service svc;
    sharded<dummy_service> shard(&svc);
    unsigned long sid = shard.invoke_on(service_reader{});
    auto act = defer(noop_cleanup{});
    act.cancel();
    optimized_optional<unsigned long> opt;
    opt.emplace(sid);
    opt.reset();
    waiter_safe safe;
    waiter_dangling dangling;
    (void)safe;
    (void)dangling;
    return transform_count<unsigned long>(x);
}

unsigned long call_selected_template(unsigned long x) {
    return transform_count<unsigned long>(x);
}

unsigned long call_nrvo_template(unsigned long x) {
    trivial_box b = make_nrvo_box<unsigned long>(x);
    return b.value;
}

void dispatch_task(task* t) noexcept {
    if (t) {
        t->run_and_dispose();
    }
}

void dispatch_io(io_completion* c, long res) noexcept {
    if (c) {
        c->complete_with(res);
    }
}

unsigned long invoke_callback(noncopyable_function<unsigned long()>& cb) {
    return cb();
}

unsigned long invoke_fn_ptr(unsigned long (*fp)()) {
    return fp();
}

struct simple_guard {
    unsigned long flag = 0;
    explicit simple_guard(unsigned long f) noexcept : flag(f) {}
    ~simple_guard() noexcept { flag = 0; }
};

unsigned long throwing_with_guard(unsigned long x) {
    simple_guard g1(x);
    simple_guard g2(x + 1);
    if (x == 0) {
        throw 1u;
    }
    return g1.flag + g2.flag;
}

unsigned long noexcept_with_throw(unsigned long x) noexcept {
    if (x == 0) {
        throw 2u;
    }
    return x;
}

unsigned long computed_noexcept_true_throw(unsigned long x) noexcept(true) {
    if (x == 0) {
        throw 4u;
    }
    return x;
}

unsigned long caught_throw(unsigned long x) noexcept {
    try {
        if (x == 0) {
            throw 3u;
        }
    } catch (unsigned int e) {
        return static_cast<unsigned long>(e);
    }
    return x;
}

unsigned long unsupported_volatile_leaf(unsigned long x) {
    volatile unsigned long v = x;
    return v;
}

unsigned long caller_of_unsupported(unsigned long x) {
    return unsupported_volatile_leaf(x);
}
