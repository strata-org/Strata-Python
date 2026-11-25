# A call of a member of json must bind one of the forms that the list admits, whatever its model
# declares (unmodelled-member): json.loads takes s, and dumps obj, and neither takes object_hook or
# default, which the model declares here.
import json
from json import dumps

print(json.loads(), json.loads("1", "2"), dumps())
print(json.loads("1", object_hook=None), dumps(1, default=None))
