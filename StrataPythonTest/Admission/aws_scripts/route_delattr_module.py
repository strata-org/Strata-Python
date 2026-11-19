import demo_task

def main():
    delattr(demo_task, "report")
    demo_task.report = 1
    demo_task.report_unavailable()

main()
