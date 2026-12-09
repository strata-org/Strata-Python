# CPython's stand-in for an SDK module whose module object is of a subclass of `module`, false
# when tested, against the import-key premise.
import sys
import types


class FalseModule(types.ModuleType):
    def __bool__(self):
        return False


sys.modules[__name__].__class__ = FalseModule
