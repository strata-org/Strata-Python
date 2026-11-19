from demo_task import report

N = "__globals__"

def main():
    def g() -> int:
        return 0
    d = getattr(g, N)
    report({}, {}, {})

main()
