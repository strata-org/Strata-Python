from demo_task import report

def main():
    a = [report, "x"]
    x = getattr(*a)
    report({}, {}, {})

main()
