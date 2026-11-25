# __init_subclass__ gets the new subclass as its first parameter, not an instance: the rules
# reject defining it (unmodelled-dunder), and cls.mro(), which may read type.mro, which the list
# doesn't hold (unmodelled-member).
class K:
    def __init_subclass__(cls) -> None:
        print(cls.mro())

class L(K):
    pass
