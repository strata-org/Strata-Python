from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(c):
    if c:
        y = 1
    return y

def main():
    z = [h(c) for c in [True, False]]
    report({}, {}, {})

main()
