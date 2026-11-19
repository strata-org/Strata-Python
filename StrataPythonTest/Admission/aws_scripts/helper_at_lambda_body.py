from demo_task import report

def hh(x):
    return x

def main():
    h = lambda: hh
    report({}, {}, {})
    y = hh(1)

main()
