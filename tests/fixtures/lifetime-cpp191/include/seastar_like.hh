#pragma once

#include <new>

namespace seastar_like {

struct default_exception_factory {};
struct steady_clock {};

struct list_hook {
    list_hook* prev = nullptr;
    list_hook* next = nullptr;
    bool linked = false;

    bool is_linked() const noexcept { return linked; }
    void unlink() noexcept {
        prev = nullptr;
        next = nullptr;
        linked = false;
    }
};

struct waiter_safe : list_hook {
    unsigned long units = 1;
    waiter_safe() = default;
    waiter_safe(waiter_safe&& other) noexcept : units(other.units) {
        if (other.is_linked()) {
            other.unlink();
            linked = true;
        }
    }
    ~waiter_safe() noexcept {
        if (is_linked()) {
            unlink();
        }
    }
};

struct waiter_dangling : list_hook {
    unsigned long units = 1;
    ~waiter_dangling() noexcept {}
};

template <typename T>
struct optimized_optional {
    bool engaged = false;
    union {
        unsigned char dummy;
        T value;
    };

    optimized_optional() noexcept : dummy(0) {}
    ~optimized_optional() noexcept { reset(); }

    void emplace(T v) noexcept {
        reset();
        ::new (static_cast<void*>(&value)) T(v);
        engaged = true;
    }

    void reset() noexcept {
        if (engaged) {
            value.~T();
            engaged = false;
        }
    }
};

template <typename T>
struct future_state {
    enum class state_tag : unsigned int {
        invalid = 0,
        future = 1,
        result = 2,
        exception = 3,
    };

    state_tag tag = state_tag::future;
    union {
        unsigned char empty_storage;
        T value;
        unsigned long error_code;
    };

    future_state() noexcept : empty_storage(0) {}
    ~future_state() noexcept {
        if (tag == state_tag::result) {
            value.~T();
        }
        tag = state_tag::invalid;
    }

    void set_value(T v) noexcept {
        ::new (static_cast<void*>(&value)) T(v);
        tag = state_tag::result;
    }

    void set_exception(unsigned long code) noexcept {
        error_code = code;
        tag = state_tag::exception;
    }
};

template <typename ExceptionFactory, typename Clock>
class basic_semaphore {
    unsigned long _count = 0;
    list_hook _waiters{};
public:
    explicit basic_semaphore(unsigned long initial) noexcept : _count(initial) {}
    unsigned long available_units() const noexcept { return _count; }
    void signal(unsigned long n) noexcept { _count += n; }
};

template <typename T>
class future {
    future_state<T> _state{};
public:
    future() noexcept = default;
    void resolve(T v) noexcept { _state.set_value(v); }
};

template <typename T>
class promise {
    future<T>* _future = nullptr;
public:
    explicit promise(future<T>* f) noexcept : _future(f) {}
    void set_value(T v) noexcept {
        if (_future) {
            _future->resolve(v);
        }
    }
};

template <typename Service>
class sharded {
    Service* _instance = nullptr;
public:
    explicit sharded(Service* s) noexcept : _instance(s) {}

    template <typename Func>
    unsigned long invoke_on(Func f) {
        return f(*_instance);
    }
};

template <typename Func>
class deferred_action {
    Func _func;
    bool _cancelled = false;
public:
    explicit deferred_action(Func f) noexcept : _func(f) {}
    void cancel() noexcept { _cancelled = true; }
    ~deferred_action() {
        if (!_cancelled) {
            _func();
        }
    }
};

template <typename Func>
deferred_action<Func> defer(Func f) noexcept {
    return deferred_action<Func>(f);
}

template <typename T>
T transform_count(T x) noexcept {
    return x + static_cast<T>(1);
}

struct trivial_box {
    unsigned long value;
    explicit trivial_box(unsigned long v) noexcept : value(v) {}
    trivial_box(const trivial_box&) = default;
    trivial_box(trivial_box&&) = default;
};

template <typename T>
trivial_box make_nrvo_box(T x) noexcept {
    trivial_box box(static_cast<unsigned long>(x) + 1ul);
    return box;
}

struct task {
    virtual void run_and_dispose() noexcept = 0;
    virtual ~task() = default;
};

struct continuation_base : task {
    virtual void run_and_dispose() noexcept override = 0;
};

struct io_completion {
    virtual void complete_with(long result) noexcept = 0;
    virtual ~io_completion() = default;
};

template <typename Sig>
class noncopyable_function;

template <typename Ret>
class noncopyable_function<Ret()> {
    using fn_t = Ret (*)();
    fn_t _fn = nullptr;
public:
    noncopyable_function() noexcept = default;
    explicit noncopyable_function(fn_t fn) noexcept : _fn(fn) {}
    Ret operator()() {
        return _fn();
    }
};

} // namespace seastar_like
