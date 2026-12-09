# The counter-example of the preload premise: the import of `preload_sdk` sets a built-in, which
# the adapters' module's body doesn't. The model's world has no such built-in, so it answers
# `not ready` where CPython answers `ready`.
import preload_sdk

try:
    print(PRELOAD_READY)
except NameError:
    print("not ready")
