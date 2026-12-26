// Source-linked fixture exercising transitive propagation of unsupported
// external/runtime scheduling hooks to callers. Never substituted with axioms.
namespace async_e2e_unsupported {

extern unsigned external_alien_submit(unsigned destination_shard, unsigned token);

unsigned middle_scheduler_relay(unsigned destination_shard, unsigned token) {
    return external_alien_submit(destination_shard, token + 1u);
}

unsigned caller_submitting_across_shards(unsigned destination_shard, unsigned token) {
    return middle_scheduler_relay(destination_shard, token);
}

} // namespace async_e2e_unsupported
