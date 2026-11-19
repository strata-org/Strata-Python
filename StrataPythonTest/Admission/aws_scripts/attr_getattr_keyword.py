from demo_task import report

def main():
    x = getattr(report, "x", default=1)
    report({}, {}, {})

main()
