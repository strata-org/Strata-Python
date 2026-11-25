# The model global deleted before main runs, so next falls back to the built-in: refused.
from _pyhard_aws import _pyhard_call_dynamodb_ListTables as next

def main():
    it = iter([1, 2, 3])
    firsts = [next(it) for k in [0, 1]]
    print(firsts, list(it))

del next
main()
