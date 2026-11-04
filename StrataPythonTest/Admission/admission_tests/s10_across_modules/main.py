# Its subclass in another module may not override lookup, and no module writes another's
# attributes.
import movie
from movie import MyDict


class Sub(MyDict):
    def __getitem__(self, k):
        return 0


movie.Movie = dict
