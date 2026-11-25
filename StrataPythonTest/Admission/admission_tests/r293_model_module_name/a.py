# A module-level list passed by name takes only constants (r293_model_module_name.specs): another
# module may write it after the call, as b does.
import lib

xs = ["a"]
r = lib.send(xs)
