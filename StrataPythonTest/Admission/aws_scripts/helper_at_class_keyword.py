from demo_task import report

def hh(x):
    return x

def main():
    class K(x=hh):
        pass
    report({}, {}, {})
    y = hh(1)

main()
