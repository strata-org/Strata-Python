from demo_task import report

def hh(x):
    return x

def main():
    def h() -> hh:
        return 0
    report({}, {}, {})
    y = hh(1)

main()
