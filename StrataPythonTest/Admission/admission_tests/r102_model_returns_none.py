# The models of a library's client classes declare None as every method's return type, also where
# the library returns a TypedDict, e.g. ListBucketsOutput for list_buckets. This test pins what the
# pass currently does with a program that subscripts such a result: the client class is open,
# because the IR states nothing about what a method that returns None gives, so the call that makes
# a client is rejected, and so is a parameter of a module's function that the client class annotates
# (r110_model_open_instances). An admitted verdict on such a program would rest on the trusted
# assumption that the models describe the library faithfully, which these models don't.
import storage

c = storage.client()
r = c.list_buckets()
names = r["Buckets"]
