from demo_task import report

def hh(x):
    return x

def main():
    match [1]:
        case [*hh]:
            pass
    report({}, {}, {})
    y = hh(1)

main()
