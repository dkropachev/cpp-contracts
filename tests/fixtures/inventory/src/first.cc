#include "api.hh"
#include "api.hh"

namespace sample {
int overloaded(int definition_name) { return definition_name + dependency_value; }
long overloaded(long value) { return value; }
Hidden::Private Hidden::secret() { return {}; }
int invoke() { return overloaded(1); }
}
