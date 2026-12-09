# The adapters' module of the premises' programs. Only client_sdk.client has an adapter, which makes
# instances of one class for the run where the stand-in makes a new class at each call; the other
# model modules have no attributes. Its body defines the class and the adapter and changes nothing
# else that a program sees.
class _Client:
    def __init__(self, name):
        self._name = name

    def describe_regions(self):
        return [self._name]


def _ad_client(name):
    return _Client(name)
