# Root functions whose analysis assumes what outside code passes them: g that a is exactly of class
# A, not of a subclass (param-exact-class), and h that d and e aren't the same dict (param-alias).
# No stage checks this, so every analysis-based rule is unchecked but model-special-methods: no
# PySpec model is given, so no value is a model value.
class A:
    def m(self) -> int:
        return 1


def g(a: A) -> int:
    return a.m()


def h(d: dict[str, int], e: dict[str, int]) -> int:
    for k in d:
        e["z"] = 1
    return 0
