from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(xs):
    n = 0
    while n < 2:
        n = n + 1
    else:
        n = 0
    return n

def main():
    y = h([1, 2])
    report({}, {}, {})

main()
