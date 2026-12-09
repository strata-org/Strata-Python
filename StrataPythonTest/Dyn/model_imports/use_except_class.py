# A model attribute alone as an except clause's class.
from botocore.exceptions import ClientError
try:
    raise ValueError("x")
except ClientError:
    print("caught")
except ValueError:
    print("value error")
