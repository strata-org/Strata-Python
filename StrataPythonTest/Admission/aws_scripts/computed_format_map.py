from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    d = "{x}".format_map({"x": g})
    report({}, {}, {})

main()
