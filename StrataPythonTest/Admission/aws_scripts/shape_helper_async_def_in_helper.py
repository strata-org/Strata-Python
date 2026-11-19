from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    async def g():
        return x
    return x

def main():
    y = h(1)
    report({}, {}, {})

main()
