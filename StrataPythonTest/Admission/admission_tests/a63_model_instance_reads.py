# A read of a model class's name through an instance, which the syntax doesn't resolve, then of a
# name that the model declares on that class: the analysis-based rule model-special-methods covers
# them, and the verdict lists it as unchecked.
import lib

c = lib.C()
x = c.Inner.ping
