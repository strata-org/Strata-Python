# The verdict on a module rests on the trusted assumptions about PySpec models exactly when a model
# value may reach it: main imports the model module lib, and hands a model value to b, which hands
# it on to c, so all three list the model trusts under trustingModels. No import connects d and e
# to these three, so no model value reaches them, and they don't, although d imports e.
import lib
import b

b.use(lib.C())
