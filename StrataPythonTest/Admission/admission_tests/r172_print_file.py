# print's file= keyword makes print call the write method of the object that it gets, and no rule
# models it, so it is rejected (unmodelled-builtin), and so is print other than as a callee, where a
# call may pass file= that the rules don't see. print's other keywords, sep= and end=, stay
# admitted.
class W:
    def write(self, s: str) -> int:
        return 0


def call(fn):
    return fn("x", file=W())


print(1, file=W())
print(1, 2, sep="-", end="\n")
p = print
p("x", file=W())
call(print)
