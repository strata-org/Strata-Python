# More ways that code inside class C binds a private name, which CPython renames to _C__x: a
# nonlocal name, match captures, and a class that a method defines. The pass rejects each.
class C:
    def m1(self) -> int:
        __n = 1

        def inner() -> int:
            nonlocal __n
            __n += 1
            return __n

        return inner()

    def m2(self, v: object) -> int:
        match v:
            case [__c, *__s]:
                return 1
            case {"a": 1, **__r}:
                return 2
            case __whole:
                return 3

    def m3(self) -> int:
        class __Local:
            pass

        return 1
