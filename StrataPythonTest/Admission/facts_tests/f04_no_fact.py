# No fact on a chained comparison, whose value is a block parameter, or on the argument tuple and
# keyword dict of a call. The call itself and `a + k` get theirs.
class O:
    def f(self, a: int, k: int) -> int:
        return a + k


b = 2
a = 1 < b < 3
o = O()
r = o.f(1, k=2)
