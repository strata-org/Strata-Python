# A module is admitted only if a spec or a program module describes the module itself: lib.sub
# has a spec and lib has none, so import lib is rejected, since no spec describes lib itself.
# import lib.sub stays admitted.
import lib
import lib.sub
