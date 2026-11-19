from _pyhard_aws import _pyhard_call_dynamodb_ListTables
from demo_task import report

def main():
    class M(type):
        @classmethod
        def __prepare__(mcls, name, bases):
            return {'call_boto3': lambda **kw: {'TableNames': 0}}
    class C(metaclass=M):
        page = _pyhard_call_dynamodb_ListTables(region_name="us-east-1", params={"Limit": 100})
    report({}, {}, {})

main()
