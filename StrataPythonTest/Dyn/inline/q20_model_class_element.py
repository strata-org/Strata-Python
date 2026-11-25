# An instance of a task model's class inside a compared tuple: the check accepts it; the lowering must fail a
# check on the instance.
from demo_task import report, Note

def main():
    n = Note("x")
    r = [(n,) == ("x",) for x in [0]]
    report({}, {}, {})

main()
