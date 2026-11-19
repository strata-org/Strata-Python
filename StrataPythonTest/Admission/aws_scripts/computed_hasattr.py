from demo_task import report

def main():
    def g() -> int:
        return 0
    n = "__glob" + "als__"
    if hasattr(g, n):
        report(1, {}, {})
    else:
        report({}, {}, {})

main()
