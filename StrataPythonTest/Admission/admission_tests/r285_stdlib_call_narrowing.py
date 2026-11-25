# A call of json.loads gives one of the types of its entry in the list of builtins, also when the
# model of json narrows its return type (r285_stdlib_call_narrowing.specs declares
# dict[str, int]): CPython's json.loads gives a list for "[1]", whose keys() raises
# AttributeError.
import json


def keys(s: str) -> object:
    return json.loads(s).keys()


print(keys('{"a": 1}'))
print(keys("[1]"))
