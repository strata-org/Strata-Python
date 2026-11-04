# ns has no __init__.py: it is a namespace package, which no module of the program defines, so
# the pass doesn't know what ns.sub reads.
import ns.sub
from ns import sub

ns.sub.f()
sub.f()
