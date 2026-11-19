from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def __getattr__(x):
    return x

def main():
    y = __getattr__(1)
    report({}, {}, {})

main()
