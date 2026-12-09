# CPython's stand-in for the SDK's module `boto3`: `client` reads its own module's `_region`,
# `region_of` counts each of its calls in the entry it reads, and `Session` is
# `boto3.session.Session`, under a second name.
from boto3.session import Session


def client(name):
    return (name, _region())


def _region():
    return "us-east-1"


def region_of(entry):
    entry.lookups += 1
    return entry.region
