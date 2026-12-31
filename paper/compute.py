"""Check the cubic in the erasure example using the Catalan recurrence."""

from ouropen_emit import Emitter

out = Emitter()
moments = [1]
for degree in range(1, 7):
    moments.append(sum(moments[i] * moments[degree - 2 - i]
                       for i in range(degree - 1)))
out.check('orthogonality', all(moments[i + 3] == 2 * moments[i + 1]
                               for i in range(3)))
out.check('unit squared norm',
          moments[6] - 4 * moments[4] + 4 * moments[2] == 1)
out.save()
