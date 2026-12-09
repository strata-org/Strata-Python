# The counter-example of the adapter's duty: CPython's client_sdk.client, as boto3's, makes a new
# class at each call, and its adapter makes instances of one class for the run. Each client's
# method reads and calls as CPython's, and so does `==` of the two bound methods; but `type`,
# `__class__`, `isinstance` and the class's function tell one class where CPython tells two, so the
# model answers `True` where CPython answers `False`.
import client_sdk

a = client_sdk.client("ec2")
b = client_sdk.client("ec2")
print(a.describe_regions(), b.describe_regions(), a.describe_regions == b.describe_regions)
print(type(a) is type(b), a.__class__ is b.__class__, isinstance(a, type(b)))
print(type(a).describe_regions is type(b).describe_regions)
