# A guaranteed error leaves the run with no states after it: the rules are unchecked.
def run(d: dict[str, int]) -> int:
    d.nosuch()
    return 0
