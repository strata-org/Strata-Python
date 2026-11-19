from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def helper():
    return 0

def main():
    report(helper(), {}, {})

main()
