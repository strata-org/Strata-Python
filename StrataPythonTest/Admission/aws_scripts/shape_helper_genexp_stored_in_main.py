from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    g = (x for x in [1, 2])
    n = 0
    for y in g:
        n = n + y
    report({}, {}, {})

main()
