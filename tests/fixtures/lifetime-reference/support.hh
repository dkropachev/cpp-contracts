template<class T> T&& header_relay(T& source) noexcept {
    return static_cast<T&&>(source);
}
