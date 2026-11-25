# The trust excludes calls of h's closure from outside; model-special-methods is unchecked anyway.
def make():
    def g(a: dict, b: dict) -> None:
        for k in a:
            b["new"] = 1
    return g


h = make()
