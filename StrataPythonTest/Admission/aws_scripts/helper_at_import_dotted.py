from demo_task import report

def hh(x):
    return x

def main():
    import hh.sub
    report({}, {}, {})
    y = hh(1)

main()
