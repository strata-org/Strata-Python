# A model import in a branch that doesn't run: main's call of next calls the built-in next. Refused: the
# import's store must be in the block that defines main.
if len("") > 0:
    from _pyhard_aws import _pyhard_call_dynamodb_ListTables as next

def main():
    it = iter([1, 2, 3])
    firsts = [next(it) for k in [0, 1]]
    print(firsts, list(it))

main()
