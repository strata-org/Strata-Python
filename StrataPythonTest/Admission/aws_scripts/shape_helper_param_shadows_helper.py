from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def g(x):
    return x

def h(g):
    return g

def main():
    y = h(1)
    z = g(2)
    report({}, {}, {})

main()
