"""Scheduling limits for ordinary Bazel actions, independent of proof policy."""

from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class BuildResources:
    jobs: int = 2
    memory_mb: int = 12000

    def __post_init__(self):
        if (type(self.jobs) is not int or not 1 <= self.jobs <= 256
                or type(self.memory_mb) is not int or not 128 <= self.memory_mb <= 1048576):
            raise ValueError("build resources require integer jobs in 1..256 and memory_mb in 128..1048576")


DEFAULT_BUILD_RESOURCES = BuildResources()


def build_resource_settings(resources):
    if type(resources) is not BuildResources:
        raise ValueError("build resources require a concrete immutable BuildResources")
    resources.__post_init__()
    return asdict(resources)


def build_resource_arguments(resources):
    settings = build_resource_settings(resources)
    return ["--jobs=" + str(settings["jobs"]), "--local_resources=memory=" + str(settings["memory_mb"])]
