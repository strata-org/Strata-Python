# Model calls inside a comprehension, with a dict of main reported after it: the check accepts it; that no
# call changes the dict rests on the premise model-frames and on the stated assumptions that a model call
# rebinds no variable and leaves no code behind that runs after it.
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report

def main():
    seen = {"a": True}
    rs = [
        _pyhard_call_ec2_DescribeRegions(region_name=r, params={})
        for r in ["a", "b"]
    ]
    report({}, {}, seen)

main()
