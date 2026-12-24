# Before the first formal release

Do not consider backward compatibility when designing, implementing, or
reviewing changes to the C++ contracts project or its Seastar integration
until the project has a formal release. Change APIs, data formats, and
implementations as needed. Update affected callers, tests, and documentation
together. Do not add compatibility shims or maintain legacy paths solely to
preserve pre-release behavior.
