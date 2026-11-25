# len and a dict's get, and a call of an AWS model function, inside comprehensions: accepted.
from _pyhard_aws import _pyhard_call_dynamodb_ListTables

def main():
    d = {"a": [1]}
    zs = [len(d.get(k, [])) for k in ["a"]]
    ws = [_pyhard_call_dynamodb_ListTables(region_name=r, params={"Limit": 10}) for r in ["us-east-1"]]
    print(zs)

main()
