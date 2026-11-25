# A name that a PySpec model imports from a member that the pass rejects by design gets that
# member's rule, in every form of reference, also through a chain of model imports, and also when
# no model declares the member, as for threading.get_native_id.
import lib
import lib2
from lib import sr

lib.sr(10)
lib.gf(0)
lib.gi()
lib.gn()
sr(10)
getattr(lib, "sr")(10)
lib2.s(10)
