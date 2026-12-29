// Event codes are split = 0, release = 1, wait = 2.
extern "C" unsigned initial() { return 0; }

extern "C" unsigned advance(unsigned state, unsigned event) {
    if (state == 0 && event == 0) return 1;
    if (state < 3 && event == 1) return state == 1 ? 2 : 3;
    if ((state == 1 || state == 2) && event == 2) return state;
    return ~0u;
}
