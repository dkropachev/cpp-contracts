struct BoundMember { void method(); };
void unrelated(BoundMember* object) { object->method(); }
template<class T> void dependent(T* object) { object->method(); }
unsigned selected() { return 16u; }
