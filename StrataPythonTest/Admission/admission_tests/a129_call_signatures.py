# Calls that bind a form that the list gives them are admitted: sorted with keywords, max of two
# values and min of one iterable, str.split, print with *args, a call through the class with the
# receiver first or of a class method without one, and starred displays, which count as their
# elements.
class C:
    def __init__(self) -> None:
        self.x = 1


xs = ["b", "a"]
c = C()
print(sorted(xs, key=len, reverse=True), max(1, 2), min(xs), "a,b".split(","))
print(*xs, sep="-")
print(str.join(", ", ["a", "b"]), dict.fromkeys([1]), getattr(c, *["x"]), getattr(c, "x", **{}))
