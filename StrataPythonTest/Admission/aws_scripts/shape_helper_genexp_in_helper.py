from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(xs):
    return any(x > 1 for x in xs)

def main():
    y = h([1, 2])
    report({}, {}, {})

main()
