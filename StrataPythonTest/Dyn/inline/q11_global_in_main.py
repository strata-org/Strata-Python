# The model global rebound by main through a global statement: refused, since the global has two writes.
from _pyhard_aws import _pyhard_call_dynamodb_ListTables

def main():
    global _pyhard_call_dynamodb_ListTables
    d = {"k": 1}
    _pyhard_call_dynamodb_ListTables = d.pop
    ys = [_pyhard_call_dynamodb_ListTables("k") for _ in [0]]
    print("k" in d)

main()
