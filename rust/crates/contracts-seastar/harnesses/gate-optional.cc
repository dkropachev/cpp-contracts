// Compile only. Select the Dev standard library specializations that own
// the stopped promise. No object from this probe is linked or executed.
#include <seastar/core/gate.hh>

using value_type = seastar::promise<>;
using payload_type = std::_Optional_payload<value_type>;
using base_type = std::_Optional_payload_base<value_type>;
using storage_type = base_type::_Storage<value_type>;

[[maybe_unused]] static void select_optional() noexcept {
    std::optional<value_type> slot;
    std::_Optional_base<value_type> base;
    payload_type payload;
    std::_Optional_payload<value_type, true, false, false> layer;
    base_type inner;
    storage_type storage;
}

[[maybe_unused]] static void select_cleanup(payload_type& payload, storage_type& storage) noexcept {
    payload.~payload_type();
    storage.~storage_type();
}
