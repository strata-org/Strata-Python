# The model module's function replaced before it is imported: refused, as an attribute write.
import _pyhard_aws
d = {"k": 1}
_pyhard_aws._pyhard_call_dynamodb_ListTables = d.pop
from _pyhard_aws import _pyhard_call_dynamodb_ListTables

def main():
    ys = [_pyhard_call_dynamodb_ListTables("k") for _ in [0]]
    print("k" in d)

main()
