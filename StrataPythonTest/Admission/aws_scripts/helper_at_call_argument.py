from demo_task import report

def hh(x):
    return x

def main():
    report(hh, {}, {})
    report(0, {}, {})
    y = hh(1)

main()
