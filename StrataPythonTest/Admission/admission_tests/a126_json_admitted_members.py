# A model of json admits loads, dumps and JSONDecodeError.
import json

try:
    print(json.loads("[1]"), json.dumps([1]))
except json.JSONDecodeError:
    print("bad")
