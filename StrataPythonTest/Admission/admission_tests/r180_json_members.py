# A model of json admits only loads, dumps and JSONDecodeError: json's other names are rejected,
# also when the model declares them.
import json

print(json.loads("1"), json.dumps(1))
print(json.load)
print(json.JSONEncoder)
