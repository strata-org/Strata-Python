from demo_task import report

def main():
    def g() -> int:
        return 0
    delattr(g, "x")
    report({}, {}, {})

main()
