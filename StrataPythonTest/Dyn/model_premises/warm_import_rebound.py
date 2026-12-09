# The counter-example of the warm-import premise: the package `parent_sdk` binds the name of its
# child `parent_sdk.child` to `None` after it imported it, and a later import sets nothing on the
# package. The model takes the package's attribute for the child module, so it answers `False`
# where CPython answers `True`.
import parent_sdk.child

print(parent_sdk.child is None)
