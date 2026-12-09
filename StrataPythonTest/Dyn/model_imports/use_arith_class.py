# Arithmetic on a model attribute whose SDK object is a class: CPython's error names its type.
import botocore.client
try:
    print(botocore.client.Config + 1)
except TypeError as e:
    print(e)
