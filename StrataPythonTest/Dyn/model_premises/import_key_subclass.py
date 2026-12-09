# The counter-example of the import-key premise: CPython's module of the key `custom_sdk` is of a
# subclass of `module`, false when tested. The model makes a module of the type `module`, so it
# answers `True module` where CPython answers `False FalseModule`.
import custom_sdk

print(bool(custom_sdk), type(custom_sdk).__name__)
