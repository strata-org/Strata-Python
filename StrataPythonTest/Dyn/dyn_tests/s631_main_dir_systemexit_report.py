# An uncaught SystemExit whose context is an AttributeError on __main__: CPython prints no
# traceback for it, so the module's __dir__ doesn't run.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
try:
    __main__.totl
except AttributeError:
    raise SystemExit(3)
