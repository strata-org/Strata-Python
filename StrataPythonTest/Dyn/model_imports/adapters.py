# Dyn's adapters, translated as the adapters' module: the adapters of boto3.client, with its
# helper, and of boto3.region_of, which do what their stand-ins do, and a placeholder for each other
# model attribute, which returns its arguments: no program compares the result of calling one with
# CPython's. The adapter of boto3.client has the stand-in's name, which its argument errors show.
def client(name):
    return (name, _region())
def _region():
    return "us-east-1"
def _ad_region_of(entry):
    entry.lookups += 1
    return entry.region
def _ad_Config(*args):
    return args
def _ad_ClientError(*args):
    return args
def _ad_Session(*args):
    return args
