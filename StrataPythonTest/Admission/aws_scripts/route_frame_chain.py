from demo_task import report

def main():
    try:
        x = 1 // 0
    except Exception as e:
        tb = e.__traceback__
        f = tb.tb_frame
        a = f.f_locals
        b = f.f_builtins
        c = f.f_back
    report({}, {}, {})

main()
