# Any, a type variable and the lazy types stay open at every position of a model's declared types,
# also under the trusted assumption about element types: a lazy type, an iterator, a generator, an
# iterable or a dict view, gives its elements later, and the assumption covers a value only when the
# library gives it. A type variable is a name that no model class or type alias declares, here T.
import lib

a = lib.f_any_elements()
b = lib.f_iterator()
g = lib.f_generator()
i = lib.f_iterable()
k = lib.f_keys()
v = lib.f_values()
it = lib.f_items()
abc = lib.f_abc_iterator()
nested = lib.f_list_of_iterators()
dv = lib.f_dict_of_iterables()
td = lib.f_td()
tv = lib.f_type_variable()
c = lib.C()
d = lib.D()
