from demo_task import report

def main():
    with report as main:
        pass
    report({}, {}, {})

main()
