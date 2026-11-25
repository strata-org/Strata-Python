# As in r306_root_object_param_absent, with h defined inside a top-level if: it is still a function
# of the module, which outside code may call.
if len("a") > 0:
    def h(x: object) -> int:
        return x.indices(3)[0]
