from demo_task import report

def hh(x):
    return x

def g():
    match 1:
        case int(hh=1):
            pass
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
