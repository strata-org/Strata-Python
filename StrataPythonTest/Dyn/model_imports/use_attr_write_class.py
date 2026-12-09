# A write of an attribute of a model attribute whose SDK object is a class: CPython's error is the
# class's.
import botocore.client
try:
    botocore.client.Config.__name__ = 5
except TypeError as e:
    print(e)
