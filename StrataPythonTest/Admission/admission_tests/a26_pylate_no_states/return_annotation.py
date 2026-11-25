# No returned value satisfies the annotation, so the run continues from nothing.
def f(x: int) -> int:
    return "s"


def run(d: dict[str, int]) -> int:
    y = f(1)
    for k in d:
        d["z"] = 1
    return 0


r = run({"a": 1})
