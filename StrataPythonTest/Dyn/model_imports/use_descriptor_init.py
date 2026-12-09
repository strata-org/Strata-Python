# A descriptor gives a model attribute as a class's `__init__`, which the class's call calls.
import boto3


class Pick:
    def __get__(self, obj, cls):
        print("selected")
        return boto3.client


class C:
    __init__ = Pick()


try:
    C("s3")
except TypeError as e:
    print(e)
