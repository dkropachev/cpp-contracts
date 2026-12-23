// These functions are extracted only. Invalid runtime operands are never called.
bool primitive_done(void* frame) { return __builtin_coro_done(frame); }
void primitive_resume(void* frame) { __builtin_coro_resume(frame); }
void primitive_destroy(void* frame) { __builtin_coro_destroy(frame); }
void* primitive_promise(void* frame) { return __builtin_coro_promise(frame, 1, false); }
void* primitive_free(void* frame) { return __builtin_coro_free(frame); }

unsigned unknown_frame() { return __builtin_coro_done(nullptr) ? 1u : 0u; }
unsigned ordinary(unsigned input) { return input; }

struct Storage {
    unsigned marker;
    explicit Storage(unsigned input) : marker(input) {}
    ~Storage() {}
};
void* primitive_record(Storage& object) {
    return __builtin_coro_promise((char*)&object, alignof(Storage), true);
}
unsigned actual_alignment() { return alignof(Storage); }

// This byte access needs ordinary object-representation rules; the restricted
// promise-pointer adapter must not admit it as a scalar-field read.
unsigned pointer_escape() {
    Storage object(0u);
    char* bytes = (char*)&object;
    return *bytes;
}
