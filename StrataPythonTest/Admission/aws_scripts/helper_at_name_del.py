from demo_task import report

def hh(x):
    return x

def main():
    hh = 1
    del hh
    report({}, {}, {})
    y = hh(1)

main()
