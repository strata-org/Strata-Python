from demo_task import report

def main():
    x = getattr(report, "x", 1, 2)
    report({}, {}, {})

main()
