# c27 with annotations in the helper: CPython never evaluates them, and their declarations, which
# the stage inlines into the comprehension's first for clause, change nothing.
def items(x):
    ys: list = [x]
    d = {}
    d.a: int
    d["k"]: int
    return ys

def main():
    try:
        return {y: True for x in [1] for y in items(x)}
    except ValueError:
        return {}

main()
