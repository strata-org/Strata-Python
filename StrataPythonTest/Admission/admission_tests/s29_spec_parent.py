# The spec module lib.sub has no parent that the pass knows, so the pass doesn't know what
# lib.sub reads: lib may bind sub to a value other than the submodule.
import lib.sub

x = lib.sub.f()
