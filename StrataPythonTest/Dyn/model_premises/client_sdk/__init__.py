# CPython's stand-in for an SDK whose `client` makes a new class at each call, as boto3's does,
# against the duty that an adapter's call does what a call of its attribute does.
def client(name):
    class Client:
        def describe_regions(self):
            return [name]

    return Client()
