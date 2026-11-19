from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    return report_unavailable

def main():
    report_unavailable = 1
    y = h(1)
    report({}, {}, {})

main()
