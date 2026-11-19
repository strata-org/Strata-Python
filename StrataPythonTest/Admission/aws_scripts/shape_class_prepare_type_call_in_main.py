from _pyhard_aws import _pyhard_call_dynamodb_ListTables
from demo_task import report

def main():
    M = type("M", (type,), {"__prepare__": classmethod(lambda mcls, n, b: {"call_boto3": report})})
    B = M("B", (), {})
    class C(B):
        page = _pyhard_call_dynamodb_ListTables(region_name="us-east-1", params={"Limit": 100})
    report({}, {}, {})

main()
