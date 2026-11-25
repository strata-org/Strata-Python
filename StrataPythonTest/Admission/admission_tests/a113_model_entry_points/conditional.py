# A def inside an if at the module's top level counts too.
ok = len([1]) > 0
if ok:
    def size(x: object) -> int:
        return len(x)
