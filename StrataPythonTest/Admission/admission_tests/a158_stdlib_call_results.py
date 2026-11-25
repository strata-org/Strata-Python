# A call of json.loads gives one of its entry's results, whatever the model of json declares
# (a158_stdlib_call_results.specs declares dict[str, int]), so a use that every result admits,
# such as str(...), is admitted. (keys(), which a list doesn't have, is rejected:
# r285_stdlib_call_narrowing.)
import json


def text(s: str) -> str:
    return str(json.loads(s))


print(text('{"a": 1}'))
