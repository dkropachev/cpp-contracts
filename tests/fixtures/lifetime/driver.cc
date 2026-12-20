#include <cstdlib>
#include <iostream>
#include <string>
namespace lifetime_fixture {
unsigned normal(unsigned); unsigned transfer(unsigned); unsigned nested(unsigned); unsigned exceptional(unsigned);
unsigned allocation_catch(unsigned); unsigned double_cleanup(); unsigned missing_cleanup(); unsigned broken_ownership();
unsigned use_after_lifetime(); unsigned constructor_failure();
}
int main(int argc, char** argv) {
    using namespace lifetime_fixture;
    if (argc != 3) return 2;
    std::string name = argv[1]; unsigned value = std::stoul(argv[2]);
    try {
        unsigned result;
        if (name == "normal") result = normal(value);
        else if (name == "transfer") result = transfer(value);
        else if (name == "nested") result = nested(value);
        else if (name == "exceptional") result = exceptional(value);
        else if (name == "allocation_catch") result = allocation_catch(value);
        else if (name == "double_cleanup") result = double_cleanup();
        else if (name == "missing_cleanup") result = missing_cleanup();
        else if (name == "broken_ownership") result = broken_ownership();
        else if (name == "use_after_lifetime") result = use_after_lifetime();
        else if (name == "constructor_failure") result = constructor_failure();
        else return 2;
        std::cout << "normal " << result << '\n';
    } catch (unsigned payload) { std::cout << "exception " << payload << '\n'; }
    catch (...) { std::cout << "exception external\n"; }
}
