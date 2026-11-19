from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    y: int = x
    return y

def main():
    y = h(1)
    report({}, {}, {})

main()
