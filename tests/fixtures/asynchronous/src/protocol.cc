// A miniature one-slot runtime. Every operation below is an ordinary callee.
// The extractor must not recognize names, invent transition axioms, or replace
// any implementation with a promise/future intrinsic.
namespace async_fixture {
// Distinct promise/future handle lifetimes over borrowed local shared storage.
// No allocator or class-specific verifier rule is needed for this protocol.
struct Promise {
    unsigned* status;
    unsigned* value;
    Promise(unsigned* state, unsigned* payload) : status(state), value(payload) {}
    ~Promise() { if (*status == 0u) *status = 3u; }
    void set_value(unsigned payload) {
        if (*status != 0u) throw 61u;
        *value = payload;
        *status = 1u;
    }
    void cancel() {
        if (*status != 0u) throw 61u;
        *status = 2u;
    }
};
struct Future {
    unsigned* status;
    unsigned* value;
    bool consumed;
    Future(unsigned* state, unsigned* payload) : status(state), value(payload), consumed(false) {}
    ~Future() {}
    unsigned get() {
        if (consumed) throw 65u;
        if (*status == 2u) throw 64u;
        if (*status == 3u) throw 63u;
        if (*status != 1u) throw 62u;
        consumed = true;
        return *value;
    }
};
unsigned distinct_handles(unsigned input) {
    unsigned status = 0u;
    unsigned value = 0u;
    Promise promise(&status, &value);
    Future future(&status, &value);
    promise.set_value(input);
    return future.get();
}
unsigned abandoned_promise() {
    unsigned status = 0u;
    unsigned value = 0u;
    Future future(&status, &value);
    { Promise promise(&status, &value); }
    return future.get();
}
unsigned cancelled_future() {
    unsigned status = 0u;
    unsigned value = 0u;
    Promise promise(&status, &value);
    Future future(&status, &value);
    promise.cancel();
    return future.get();
}
unsigned consumed_future() {
    unsigned status = 0u;
    unsigned value = 0u;
    Promise promise(&status, &value);
    Future future(&status, &value);
    promise.set_value(19u);
    unsigned first = future.get();
    return future.get();
}

struct State {
    unsigned outcome; // 0 pending, 1 value, 2 cancelled, 3 exception
    unsigned value;
    unsigned continuation;
    unsigned continuation_value;
    unsigned current_shard;
    unsigned owner_shard;
    unsigned queued;
    unsigned destination;
    unsigned resource_owner;
    unsigned resource_live;
    unsigned* resource;
    unsigned cleanups;
    State(unsigned owner)
        : outcome(0), value(0), continuation(0), continuation_value(0),
          current_shard(owner), owner_shard(owner), queued(0), destination(owner),
          resource_owner(owner), resource_live(1), resource(new unsigned(73u)), cleanups(0) {}
    ~State() {
        if (resource_live) {
            delete resource;
            resource = nullptr;
            resource_live = 0;
            cleanups = cleanups + 1u;
        }
    }
};

void require_owner(State& state) {
    if (state.current_shard != state.owner_shard) throw 41u;
}
void dispatch_continuation(State& state) {
    require_owner(state);
    if (state.continuation == 1u && state.outcome == 1u) {
        state.continuation_value = state.value + 1u;
        state.continuation = 2u;
    }
}
void promise_set_value(State& state, unsigned value) {
    require_owner(state);
    if (state.outcome != 0u) throw 42u;
    state.value = value;
    state.outcome = 1u;
    dispatch_continuation(state);
}
void promise_set_exception(State& state, unsigned value) {
    require_owner(state);
    if (state.outcome != 0u) throw 42u;
    state.value = value;
    state.outcome = 3u;
}
void future_then(State& state) {
    require_owner(state);
    if (state.continuation != 0u) throw 43u;
    state.continuation = 1u;
    dispatch_continuation(state);
}
unsigned future_get(State& state) {
    require_owner(state);
    if (state.outcome == 3u) throw state.value;
    if (state.outcome != 1u) throw 44u;
    return state.value;
}
void cancel(State& state) {
    require_owner(state);
    if (state.outcome != 0u) throw 45u;
    state.outcome = 2u;
    state.continuation = 3u;
    if (state.resource_live) {
        delete state.resource;
        state.resource = nullptr;
        state.resource_live = 0;
        state.cleanups = state.cleanups + 1u;
    }
}
void send(State& state, unsigned destination, bool transfer) {
    require_owner(state);
    if (state.queued) throw 46u;
    if (state.resource_live && state.resource_owner != destination && !transfer) throw 47u;
    state.destination = destination;
    state.queued = 1u;
    if (transfer) state.resource_owner = destination;
}
void receive(State& state, unsigned active_shard) {
    if (!state.queued || active_shard != state.destination) throw 48u;
    if (state.resource_live && state.resource_owner != active_shard) throw 49u;
    state.current_shard = active_shard;
    state.owner_shard = active_shard;
    state.queued = 0u;
}
unsigned read_resource(State& state) {
    require_owner(state);
    if (!state.resource_live) throw 50u;
    if (state.resource_owner != state.current_shard) throw 51u;
    return *state.resource;
}
void broken_send(State& state, unsigned destination) {
    // Deliberately omits the ownership transfer/guard. A checker must inspect
    // this actual body and cannot use send()'s contract for it.
    state.destination = destination;
    state.queued = 1u;
}

unsigned complete(unsigned value) {
    State state(0u);
    promise_set_value(state, value);
    return future_get(state);
}
unsigned continuation_before(unsigned value) {
    State state(0u);
    future_then(state);
    promise_set_value(state, value);
    return state.continuation_value;
}
unsigned continuation_after(unsigned value) {
    State state(0u);
    promise_set_value(state, value);
    future_then(state);
    return state.continuation_value;
}
unsigned observe_continuation_before(unsigned input) {
    unsigned expected = input + 1u;
    unsigned actual = continuation_before(input);
    if (actual != expected) return 99u;
    return 2u;
}
unsigned observe_continuation_after(unsigned input) {
    unsigned expected = input + 1u;
    unsigned actual = continuation_after(input);
    if (actual != expected) return 99u;
    return 2u;
}
unsigned cancellation() {
    State state(0u);
    future_then(state);
    cancel(state);
    return state.outcome * 100u + state.continuation * 10u + state.cleanups;
}
unsigned exceptional_completion(unsigned value) {
    State state(0u);
    promise_set_exception(state, value);
    try { return future_get(state); }
    catch (unsigned payload) { return payload; }
}
unsigned transfer(unsigned destination) {
    State state(0u);
    send(state, destination, true);
    receive(state, destination);
    promise_set_value(state, 19u);
    unsigned value = future_get(state);
    unsigned resource = read_resource(state);
    return value + resource;
}
unsigned transferred_resource(unsigned destination) {
    State state(0u);
    send(state, destination, true);
    receive(state, destination);
    if (state.current_shard != destination || state.owner_shard != destination ||
        state.resource_owner != destination || state.queued != 0u) return 0u;
    return *state.resource;
}
unsigned wrong_shard() {
    State state(0u);
    state.current_shard = 1u;
    promise_set_value(state, 19u);
    return future_get(state);
}
unsigned missing_transfer() {
    State state(0u);
    send(state, 1u, false);
    return 0u;
}
unsigned wrong_resource_shard() {
    State state(0u);
    state.current_shard = 1u;
    state.owner_shard = 1u;
    return read_resource(state);
}
unsigned broken_transfer() {
    State state(0u);
    broken_send(state, 1u);
    receive(state, 1u);
    return 0u;
}
unsigned duplicate_completion() {
    State state(0u);
    promise_set_value(state, 19u);
    promise_set_value(state, 20u);
    return future_get(state);
}
unsigned cancel_then_complete() {
    State state(0u);
    cancel(state);
    promise_set_value(state, 19u);
    return future_get(state);
}
unsigned never_dispatched() {
    State state(0u);
    future_then(state);
    send(state, 0u, true);
    // Safety here cannot entail that a scheduler will ever receive this slot.
    return state.outcome;
}
extern void unknown_runtime(State&);
unsigned runtime_dependency() { State state(0u); unknown_runtime(state); return state.outcome; }
}
