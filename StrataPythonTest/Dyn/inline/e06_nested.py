# Nested comprehensions with model calls, len and get: accepted, with four comprehension operations (the
# comprehension in the source of the second for clause counts too).
from _pyhard_aws import _pyhard_call_dynamodb_ListTables

def main():
    regions = ["r1", "r2"]
    pages = {r: _pyhard_call_dynamodb_ListTables(region_name=r, params={"Limit": 10}) for r in regions}
    names = {r + "/" + n: True for r in regions for n in [m for m in pages[r].get("TableNames", [])]}
    sizes = [len(n) for n in names]
    print(sizes)

main()
