# A spec class that derives from another spec exception class is an exception class too
# (a35_spec_exceptions.specs).
import botocore

try:
    botocore.call()
except botocore.ClientError:
    pass
