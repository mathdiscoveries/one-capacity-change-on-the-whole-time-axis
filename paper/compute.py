"""Enumerate crossing bills for complete groups of the two paths."""

# Standard Library
from itertools import product

# First Party
from ouropen_emit import Emitter


def main():
    out = Emitter()
    bits = list(product(range(2), repeat=2))
    for rate, winner in [(1, (0, 0)), (3, (1, 1))]:
        bills = {(i, j): rate * (1 - i) + 4 * i * (1 - j) + 2 * j
                 for i, j in bits}
        out.check(f'unique_{rate}', all(bills[winner] < bills[p]
                                        for p in bits if p != winner))
    incoming = [1 - k for k in range(2)]
    complete = [cost + 2 * k for k, cost in enumerate(incoming)]
    out.check('outside', complete[0] < complete[1])
    out.emit('saving', incoming[0] - incoming[1],
             note='Saving on the last unit when only the incoming arc fits')
    out.save()


if __name__ == '__main__':
    main()
