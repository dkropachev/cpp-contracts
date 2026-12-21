"""Inventory the instantiated constructor regression with real Boost headers."""

from test_inventory import InventoryFixture


class InstantiatedConstructorTests(InventoryFixture):
    def test_instantiated_out_of_line_constructor_initializer_ownership(self):
        header = self.root / "include/instantiated.hh"
        header.write_text('''
#include <boost/program_options/parsers.hpp>
template<class T> struct Base { Base(T) {} };
template<class T> struct Instantiated : Base<T> { Instantiated(T); };
template<class U> Instantiated<U>::Instantiated(U value) : Base<U>(value) {}
inline void use_instantiated() { Instantiated<int> value(1); }
inline void use_parser(int argc, const char* const argv[]) {
    boost::program_options::command_line_parser parser(argc, argv);
}
''')
        for name in ("first", "second"):
            (self.root / f"src/{name}.cc").write_text('#include "instantiated.hh"\n')
        before = self.run_inventory()
        for profile in before["profiles"]:
            self.assertEqual(profile["status"], "inventoried", profile)
        header.write_text(header.read_text().replace("Base<U>(value)", "Base<U>(value ? value : U{})"))
        after = self.run_inventory()
        for old, new in zip(before["profiles"], after["profiles"]):
            self.assertEqual(new["status"], "inventoried", new)
            self.assertEqual({entry["id"] for entry in old["functions"]},
                             {entry["id"] for entry in new["functions"]})
