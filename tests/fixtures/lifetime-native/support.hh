template<class Action> struct Guard {
    Action action;
    bool cancelled = false;
    explicit Guard(Action&& value) noexcept : action(static_cast<Action&&>(value)) {}
    Guard(Guard&& other) noexcept : action(static_cast<Action&&>(other.action)), cancelled(other.cancelled) {
        other.cancelled = true;
    }
    ~Guard() { if (!cancelled) { action(); }; }
    void cancel() noexcept { cancelled = true; }
};
