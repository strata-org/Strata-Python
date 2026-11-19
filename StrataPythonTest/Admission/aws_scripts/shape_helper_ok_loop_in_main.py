from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    return x

def main():
    n = 0
    for r in [1, 2]:
        n = n + h(r)
    report({}, {}, {})

main()
