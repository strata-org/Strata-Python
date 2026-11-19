from demo_task import report

def main():
    g = (x for x in [1])
    f = g.gi_frame
    report({}, {}, {})

main()
