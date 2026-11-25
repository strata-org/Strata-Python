# A library exception may hold a module down its __context__ chain: in CPython 3.12, the second
# __context__ of this ValueError has the json module as its obj. The pass rejects e.__context__ as
# not yet, so the verdict doesn't rest on the assumption that no raised value reaches a module.
# The pass reads no model of logging.config, a CPython module, so the import is rejected too.
import logging.config

try:
    logging.config.BaseConfigurator({}).resolve("json.nope")
except ValueError as e:
    m = e.__context__.__context__.obj
    print(m)
