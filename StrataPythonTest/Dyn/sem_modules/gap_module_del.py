# A deletion of an attribute of the module dataclasses.
import dataclasses
print(hasattr(dataclasses, "MISSING"))
del dataclasses.MISSING
print(hasattr(dataclasses, "MISSING"))
