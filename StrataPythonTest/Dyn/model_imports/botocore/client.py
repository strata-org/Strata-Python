# CPython's stand-in for the SDK's module `botocore.client`.
class Config:
    def __init__(self, *args):
        self.args = args
