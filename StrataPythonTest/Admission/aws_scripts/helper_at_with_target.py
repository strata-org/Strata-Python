from demo_task import report

def hh(x):
    return x

def main():
    with report as hh:
        pass
    report({}, {}, {})
    y = hh(1)

main()
