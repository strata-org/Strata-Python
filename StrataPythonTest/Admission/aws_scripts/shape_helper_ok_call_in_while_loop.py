from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    return x

def main():
    i = 0
    while i < 3:
        y = h(i)
        i = i + 1
    report({}, {}, {})

main()
