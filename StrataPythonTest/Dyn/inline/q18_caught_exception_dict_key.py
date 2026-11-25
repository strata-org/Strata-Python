# A caught exception inside a tuple that a dict display hashes: the check accepts it; the lowering must fail
# a check on the key, which is not a str, int, bool or None.
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report

def main():
    try:
        resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={"DryRun": False})
    except Exception as e:
        r = [{(e,): 1}.get("x") for x in [0]]
        report({}, {}, {})
        return
    report({}, {}, {})

main()
