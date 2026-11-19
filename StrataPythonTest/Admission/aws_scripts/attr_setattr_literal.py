from demo_task import report

def main():
    def g() -> int:
        return 0
    setattr(g, "x", 1)
    report({}, {}, {})

main()
