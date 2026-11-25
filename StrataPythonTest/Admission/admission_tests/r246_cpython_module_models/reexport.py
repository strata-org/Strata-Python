# The model of lib imports timeit.timeit, whose model the pass drops, so lib.t is ambiguous.
import lib

x = lib.t("1")
