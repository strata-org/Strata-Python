import demo_task
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    setattr(demo_task, "report", 1)
    report({}, {}, {})

main()
