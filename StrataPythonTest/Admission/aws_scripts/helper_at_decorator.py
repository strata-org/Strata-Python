from demo_task import report

def hh(x):
    return x

def main():
    @hh
    def h():
        return 0
    report({}, {}, {})
    y = hh(1)

main()
