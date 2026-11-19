from demo_task import report

def main():
    def g() -> int:
        return 0
    x = getattr(g, "__name__")
    report({}, {}, {})

main()
