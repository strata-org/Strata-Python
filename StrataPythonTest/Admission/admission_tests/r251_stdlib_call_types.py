# A call of json.loads gives one of the types of its entry in the list of builtins, whatever the
# model of json declares (r251_stdlib_call_types.specs declares int | str): CPython's json.loads
# gives a list for "[1]", whose keys() raises AttributeError.
import json


def keys(s: str) -> object:
    return json.loads(s).keys()


print(keys('{"a": 1}'))
print(keys("[1]"))
