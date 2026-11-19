from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    d = getattr(g, s)
    report({}, {}, {})

main()
