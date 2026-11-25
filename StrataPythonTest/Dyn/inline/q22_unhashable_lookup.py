# The same key as q21 in an in test and an item read on a dict: the check accepts both; the lowering must
# fail a check on the key.
from demo_task import report

def main():
    xs = [0]
    d = {"a": 1}
    r = [(xs,) in d for x in [0]]
    s = [d[(xs,)] for x in [0]]
    report({}, {}, {})

main()
