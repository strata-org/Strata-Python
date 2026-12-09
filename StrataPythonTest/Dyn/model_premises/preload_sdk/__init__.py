# CPython's stand-in for an SDK module whose import sets a built-in, against the preload premise.
import builtins

builtins.PRELOAD_READY = "ready"
