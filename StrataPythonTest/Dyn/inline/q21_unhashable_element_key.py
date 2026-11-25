# A tuple key that holds a list, which CPython can't hash: the check accepts it; the lowering must fail a
# check on the key, which is not a str, int, bool or None.
from demo_task import report

def main():
    xs = [0]
    r = [{(xs,): 1} for x in [0]]
    report({}, {}, {})

main()
