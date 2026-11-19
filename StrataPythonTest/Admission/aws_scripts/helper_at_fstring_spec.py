from demo_task import report

def hh(x):
    return x

def main():
    x = f"{1:{hh}}"
    report({}, {}, {})
    y = hh(1)

main()
