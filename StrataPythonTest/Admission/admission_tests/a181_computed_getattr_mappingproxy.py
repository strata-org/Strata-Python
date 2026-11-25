# A computed read gives A's mappingproxy, and mp.get("m") calls mappingproxy.get. The program is
# admitted: what the member rules claim about mp rests on computed-attribute-name, which the verdict
# lists as unchecked.
class A:
    def m(self) -> int:
        return 1


n = "__di" + "ct__"
mp = getattr(A, n)
print(mp.get("m"))
