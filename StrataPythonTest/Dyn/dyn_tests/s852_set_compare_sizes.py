# Set comparisons whose answer the two sizes decide call no __eq__ of a member: == and != with
# different sizes, < and > with equal sizes, and <= and >= when the left set is the larger or the
# smaller one.
class K:
    def __init__(self, n):
        self.n = n
    def __eq__(self, other):
        print("eq", self.n, other.n)
        return self.n == other.n
    def __hash__(self):
        return self.n
class SS(set):
    pass
class FS(frozenset):
    pass
print({K(2)} == {K(2), K(3)})
print({K(2)} != {K(2), K(3)})
print({K(2)} > {K(2)})
print({K(2), K(3)} < {K(2), K(3)})
print({K(2), K(3)} <= {K(2)})
print({K(2)} >= {K(2), K(3)})
print(frozenset({K(2)}) < {K(2)})
print(frozenset({K(2)}) == frozenset({K(2), K(3)}))
print({K(2)} < SS({K(2)}))
print(FS({K(2)}) != SS({K(2), K(3)}))
# When the sizes don't decide, the members are compared.
print({K(2)} < {K(2), K(3)})
print({K(2)} == {K(2)})
