from _pyhard_aws import _pyhard_call_dynamodb_ListTables
from demo_task import report

def g():
    type X = _pyhard_call_dynamodb_ListTables(region_name="us-east-1", params={"Limit": 100})
    report({}, {}, {})

def main():
    g()

main()
