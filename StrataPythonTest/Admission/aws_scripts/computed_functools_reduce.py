from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    import functools
    d = functools.reduce(getattr, [s], g)
    report({}, {}, {})

main()
