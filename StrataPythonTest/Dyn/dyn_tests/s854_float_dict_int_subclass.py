# A dict lookup of an instance of a subclass of int that defines __eq__, with more than 48 bits,
# among float keys: CPython's float comparison calls the instance's __eq__, which the model doesn't
# do yet: it stops with a gap.
class I(int):
    def __eq__(self, o):
        return False
    __hash__ = int.__hash__
d = {2.0**53: "found"}
print(d.get(I(2**53)))
