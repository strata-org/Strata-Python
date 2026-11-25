# A caught exception as an element of the list that `in` searches: the check accepts it; the lowering must
# fail a check on the exception.
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report

def main():
    try:
        resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={"DryRun": False})
    except Exception as e:
        es = [e]
        r = ["x" in es for x in [0]]
        report({}, {}, {})
        return
    report({}, {}, {})

main()
