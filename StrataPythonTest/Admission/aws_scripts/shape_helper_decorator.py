from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def deco(f):
    return f

@deco
def h(x):
    return x

def main():
    y = h(1)
    report({}, {}, {})

main()
