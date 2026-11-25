from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(xs):
    n = 0
    for x in xs:
        n = n + x
    return n

def main():
    y = h([1, 2])
    report({}, {}, {})

main()
