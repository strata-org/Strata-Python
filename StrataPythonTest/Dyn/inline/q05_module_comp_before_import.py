# A comprehension in the module body, which runs before the import that binds next: refused.
it = iter([1, 2, 3])
firsts = [next(it) for k in [0, 1]]
from _pyhard_aws import _pyhard_call_dynamodb_ListTables as next

def main():
    print(firsts, list(it))

main()
