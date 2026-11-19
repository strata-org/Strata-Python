from demo_task import report

def main():
    def g() -> int:
        return 0
    for n in ["__globals__"]:
        d = getattr(g, n)
        d["main"]()
    report({}, {}, {})

main()
