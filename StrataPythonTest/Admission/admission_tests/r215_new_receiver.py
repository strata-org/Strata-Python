# __new__ gets the class as its first parameter, not an instance: the rules reject defining it
# (mro-bypass), cls.mro(), which may read type.mro, which the list doesn't hold
# (unmodelled-member), and object.__new__ (unmodelled-dunder, unmodelled-builtin).
class K:
    def __new__(cls) -> 'K':
        print(cls.mro())
        return object.__new__(cls)

K()
