from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(r):
    try:
        resp = _pyhard_call_ec2_DescribeRegions(region_name=r, params={})
    except Exception:
        return False
    return True

def main():
    y = h("us-east-1")
    report({}, {}, {})

main()
