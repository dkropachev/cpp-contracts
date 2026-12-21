struct MacroObject {
    explicit MacroObject(unsigned) {}
    ~MacroObject() {}
};
#define CONSTRUCT(X) MacroObject(X)
void macro_object() { MacroObject value = CONSTRUCT(1u); }
