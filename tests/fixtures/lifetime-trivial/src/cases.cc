#include <coroutine>

// Supporting bodies are selected through actual compiler references.
unsigned standard_handle(unsigned input) {
    auto handle = std::coroutine_handle<>::from_address(nullptr);
    if (handle) return 0u;
    return input == input ? 1u : 0u;
}
