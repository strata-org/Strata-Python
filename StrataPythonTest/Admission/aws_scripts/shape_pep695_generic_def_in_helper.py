from _pyhard_aws import _pyhard_call_dynamodb_ListTables
from demo_task import report

def g():
    def f[T: _pyhard_call_dynamodb_ListTables(region_name="us-east-1", params={"Limit": 100})](x: T) -> T:
        return x
    report({}, {}, {})

def main():
    g()

main()
