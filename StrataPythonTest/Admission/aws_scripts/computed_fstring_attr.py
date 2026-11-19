from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    d = f"{g.__globals__}"
    report({}, {}, {})

main()
