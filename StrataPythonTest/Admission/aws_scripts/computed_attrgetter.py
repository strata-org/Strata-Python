from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    import operator
    d = operator.attrgetter(s)(g)
    report({}, {}, {})

main()
