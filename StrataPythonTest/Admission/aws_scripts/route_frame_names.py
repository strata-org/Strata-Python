from demo_task import report

def main():
    x = report.f_globals
    y = report.tb_frame
    report({}, {}, {})

main()
