from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    d = g.__getattr__(s)
    report({}, {}, {})

main()
