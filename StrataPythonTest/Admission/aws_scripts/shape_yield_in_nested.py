from demo_task import report

def main():
    def g():
        yield 1
    report({}, {}, {})

main()
