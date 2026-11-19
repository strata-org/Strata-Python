from demo_task import report

def hh(x):
    return x

def g():
    match {}:
        case {**hh}:
            pass
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
