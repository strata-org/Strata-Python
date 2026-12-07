# The module type's __setattr__, which is object's, on a module.
import dataclasses
print(type(dataclasses).__setattr__ is object.__setattr__)
type(dataclasses).__setattr__(dataclasses, "x", 1)
print(dataclasses.x)
