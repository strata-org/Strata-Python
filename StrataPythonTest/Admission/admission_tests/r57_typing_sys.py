# typing.sys is the sys module, so typing.sys.modules is sys.modules. The pass rejects it as an
# unmodelled member of typing (not yet), not as introspection: it can't tell which members of a
# module are modules.
import typing

n = len(typing.sys.modules)
