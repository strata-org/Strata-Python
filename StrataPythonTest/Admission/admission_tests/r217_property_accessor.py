# K.p.fget is the function of a property, which a call passes any value as its first parameter,
# here a list; the rules reject the read of property.fget (unmodelled-member).
class K:
    def __init__(self) -> None:
        self.n = [1]
    @property
    def p(self) -> int:
        return self.n.count(1)

print(K.p.fget([1, 2]))
