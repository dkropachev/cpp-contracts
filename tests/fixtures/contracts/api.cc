#include "api.hh"
namespace sample {
int overloaded(int definition_name) { return definition_name + 1; }
long overloaded(long value) { return value + 1; }
}
