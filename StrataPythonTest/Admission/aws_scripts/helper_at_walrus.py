from demo_task import report

def hh(x):
    return x

def main():
    if (hh := 1):
        pass
    report({}, {}, {})
    y = hh(1)

main()
