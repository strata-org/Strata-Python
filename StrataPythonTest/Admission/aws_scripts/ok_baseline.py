from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    try:
        resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={})
    except Exception:
        report_unavailable()
        return
    regions = resp.get("Regions", [])
    report({}, {}, {})

main()
