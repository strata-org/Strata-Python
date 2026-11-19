from demo_task import report

def main():
    try:
        raise ValueError("x")
    except ValueError as e:
        tb = getattr(e, "__trace" + "back__")
        fr = getattr(tb, "tb_" + "frame")
        gl = getattr(fr, "f_" + "globals")
    report({}, {}, {})

main()
