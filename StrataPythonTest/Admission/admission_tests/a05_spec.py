# A module with a PySpec spec admits the names the spec declares (a05_spec.specs).
import mylib
from mylib import Client

c = Client()
r = mylib.fetch(c)
