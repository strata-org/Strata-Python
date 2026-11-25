# The model global rebound through globals() by main: the check accepts it; admission refuses globals(), and
# the check relies on that.
from _pyhard_aws import _pyhard_call_dynamodb_ListTables

def main():
    d = {"k": 1}
    globals()["_pyhard_call_dynamodb_ListTables"] = d.pop
    ys = [_pyhard_call_dynamodb_ListTables("k") for _ in [0]]
    print("k" in d)

main()
