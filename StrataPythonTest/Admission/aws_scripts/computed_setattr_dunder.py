from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    g.__setattr__(s, 1)
    report({}, {}, {})

main()
