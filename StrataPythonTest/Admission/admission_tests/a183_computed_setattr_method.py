# A computed write replaces the method m of k with a function that returns a str, so k.m() * 2 is
# "ss" in CPython. The program is admitted: what the member rules claim about k.m rests on
# computed-attribute-name, which the verdict lists as unchecked.
class K:
    def m(self):
        return 1


k = K()
setattr(k, "m" + "", lambda: "s")
v = k.m() * 2
