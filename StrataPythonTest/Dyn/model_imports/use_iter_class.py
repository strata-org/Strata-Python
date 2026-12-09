# Iteration over a model attribute whose SDK object is a class: CPython's error names its type.
import botocore.client
try:
    for x in botocore.client.Config:
        print(x)
except TypeError as e:
    print(e)
