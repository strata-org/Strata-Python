# A method that has a builtin's name, and the builtin called elsewhere: the analysis reads the
# call as one of a name that is never bound, so the module gets no facts.
class C:
    def sorted(self) -> int:
        return 1


xs = sorted([3, 1])
n = C().sorted() + len(xs)
