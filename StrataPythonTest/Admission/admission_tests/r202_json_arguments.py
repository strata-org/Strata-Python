# The list admits json.loads(s) and json.dumps(obj) only, so a call with another argument is
# rejected, e.g. object_hook or default, and so is json.loads other than as a callee, where a call
# through another name may pass them (unmodelled-member), which the model rules reject too, as a
# model function used other than as a callee (model-names).
import json

print(json.loads("{}", object_hook=None), json.dumps(1, default=None))
f = json.loads
print(f("1"))
