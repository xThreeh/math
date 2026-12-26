"""Checks of the paper: the solutions for 24, 26 and 40 piles, move by move, those for 79 and 157 piles that come from
the one for 40, and the least number of moves for up to 6 piles.
It uses only Python and only the definition of a move.

    python checks.py          about ten seconds
"""
import re
from itertools import product
from pathlib import Path

SOLUTIONS = {24: """
R(1,24) R(1,24) W(1,22) W(1,23) W(2,21) R(5,23) R(4,23) W(2,21) W(3,18) W(3,20) W(4,17) W(4,22) W(5,16) W(5,22)
W(16,18) R(13,22) W(7,13) W(9,12) R(17,19) R(12,22) W(6,13) W(6,16) W(13,14) W(14,17) R(16,21) W(7,18) R(18,20)
R(16,21) W(8,12) R(13,20) R(15,19) W(14,15) W(15,16) W(16,17) W(17,18) W(12,13) W(13,14) W(14,15) W(15,16) W(16,17)
W(10,11) W(11,12) W(12,13) W(13,14) W(14,15) W(15,16) W(11,12) W(12,13) W(10,11) W(9,10) W(8,9) W(10,11) W(9,10)
W(11,12) W(10,11) W(12,13) W(11,12) W(13,14) W(14,15) W(13,14) W(12,13)""", 26: """
W(1,26) R(2,26) W(1,25) W(2,24) R(3,26) W(2,25) R(6,25) W(3,21) W(3,23) R(7,25) R(9,24) R(5,24) W(4,17) W(4,21)
R(12,23) R(8,23) R(15,22) W(5,14) W(6,13) R(14,22) R(14,21) W(5,14) R(16,19) R(10,20) R(9,22) R(13,16) W(11,13)
R(9,11) W(16,18) R(13,16) W(12,13) R(8,21) W(6,9) R(17,19) W(7,8) W(8,9) W(9,10) W(10,11) W(11,12) W(12,13) W(13,14)
W(14,15) W(15,16) W(16,17) W(17,18) W(16,17) W(15,16) W(9,10) W(10,11) W(11,12) W(8,9) W(7,8) W(9,10) W(8,9) W(10,11)
W(9,10) W(11,12) W(10,11) W(12,13) W(11,12) W(13,14) W(12,13) W(14,15) W(15,16) W(13,14) W(14,15)""", 40: """
R(1,40) W(1,3) R(5,39) R(6,38) R(7,37) R(8,36) R(9,35) R(10,34) R(11,33) R(12,32) R(13,31) R(14,30) R(15,29)
R(16,28) R(17,27) R(18,26) R(19,25) R(20,24) R(21,23) W(3,11) W(2,21) R(5,22) R(6,21) R(7,20) R(8,19) R(9,18)
R(10,17) R(11,16) R(12,15) R(4,13) W(6,12) R(7,10) W(4,6) W(8,11) R(6,8) R(3,4) R(5,7) R(4,6) W(6,8) R(8,9) R(4,6)
R(11,12) R(9,11) R(7,12) W(12,14) R(13,18) R(14,16) R(11,13) R(18,19) R(8,9) R(6,7) R(16,17) R(19,20) R(17,18)
W(9,11) R(7,9) R(13,14) R(20,21) R(5,7) R(18,19) R(10,11) R(14,15) R(7,8) R(15,17) R(11,12) R(9,10) R(12,13)
R(10,11) R(13,15) R(11,12) R(6,7) R(12,14) R(8,10) R(15,16) R(12,13) R(17,18) W(13,15) R(16,17) R(11,12) W(18,20)
R(15,16) W(9,11) R(14,15) R(11,13) R(10,11) R(13,14) R(7,8) W(11,13) W(14,18) R(10,11) R(13,14) R(8,10) W(10,13)
R(11,12) R(8,9) R(5,6) R(7,8) R(4,7) W(8,10) W(20,22) R(7,8) W(8,11) R(9,10) W(18,20) W(12,14) R(17,18) R(6,7)
R(3,4) W(15,17) R(10,11) R(2,3) R(7,8) R(5,6) R(11,12) R(1,2) W(13,15) R(22,40) W(21,23) W(20,24) W(19,25) W(18,26)
W(17,27) W(16,28) W(15,29) W(14,30) W(13,31) W(12,32) W(11,33) W(10,34) W(9,35) W(8,36) W(7,37) W(6,38) W(1,39)
R(5,22) R(4,21) R(3,39) R(21,38) R(2,37)"""}


def moves(text):
    """The boundaries of the moves, in order."""
    for kind, a, b in re.findall(r"([RW])\((\d+),(\d+)\)", text):
        a, b = int(a), int(b)
        yield from range(b - 1, a - 1, -1) if kind == "W" else range(a, b)


def replay(n, text):
    """Follows the moves with the piles {n,n}, ..., {1,1}. Returns how many there are, and the moves in which the
    conditions for equality fail, each with twice the change of Psi."""
    piles, count, short = [[n - i, n - i] for i in range(n)], 0, []
    opened, closed = [0] * n, [0] * n
    for i in moves(text):
        left, right = piles[i - 1], piles[i]
        x, y = max(left), min(right)
        assert x > y, (n, count)
        same = left[0] == left[1], right[0] == right[1]
        left.remove(x), right.remove(y)
        z, w = left[0], right[0]
        count += 1
        if not (y <= z <= x and y <= w <= x):
            short.append((count, 2 * sgn(y - x) + sgn(z - x) - sgn(z - y) + sgn(y - w) - sgn(x - w)))
        left.append(y), right.append(x)
        for j, before in zip((i - 1, i), same):
            opened[j] += before
            closed[j] += piles[j][0] == piles[j][1]
    assert piles == [[i, i] for i in range(1, n + 1)], n
    assert opened == closed == [1] * n, n
    return count, short


def reverses(n, places):
    """Whether these moves, each with the largest card on the left and the smallest on the right, reverse the piles."""
    piles = [[n - i, n - i] for i in range(n)]
    for i in places:
        left, right = piles[i - 1], piles[i]
        x, y = max(left), min(right)
        left.remove(x), right.remove(y)
        left.append(y), right.append(x)
    return piles == [[i, i] for i in range(1, n + 1)]


SWEEP = (2, 0, 3, 1)


def positions(n, places):
    """The same moves as permutations of the four positions of two piles, with the two cards of a number told apart."""
    cards, out = list(range(2 * n, 0, -1)), []
    for i in places:
        a, b, c, d = cards[2 * i - 2:2 * i + 2]
        out.append((i, ((2, 0) if c < a else (0, 2)) + ((3, 1) if d < b else (1, 3))))
        cards[2 * i - 2:2 * i + 2] = [(a, b, c, d)[k] for k in out[-1][1]]
    assert cards == list(range(1, 2 * n + 1)), n
    return out


def lift(m, word):
    """Theorem 2 of Vaid: from a solution for m piles that begins with R(1,m), one for 2m - 1 piles."""
    assert word[:m - 1] == [(i, SWEEP) for i in range(1, m)], m
    n = 2 * m - 1
    waves = [(i, SWEEP) for a in range(1, m) for i in range(a, n + 1 - a)]
    return waves + word[m - 1:] + waves[::-1]


def follow(n, word):
    """Whether the permutations reverse the piles, with one card of each pile exchanged in every move."""
    cards = [n - i // 2 for i in range(2 * n)]
    for i, p in word:
        assert 1 <= i < n and sorted(p) == [0, 1, 2, 3] and len({k // 2 for k in p[:2]}) == 2
        four = cards[2 * i - 2:2 * i + 2]
        cards[2 * i - 2:2 * i + 2] = [four[k] for k in p]
    return cards == [1 + i // 2 for i in range(2 * n)]


def bound(n):
    return -(-n * (2 * n - 1) // 3)


def forty():
    """What the paper says of the solution for 40 piles and of the larger ones that come from it."""
    places = list(moves(SOLUTIONS[40]))
    assert replay(40, SOLUTIONS[40]) == (1054, [(532, -4), (587, -4)]) and bound(40) == 1054
    assert reverses(40, places) and not any(reverses(40, places[:k] + places[k + 1:]) for k in range(1054))
    word = positions(40, places)
    for m, count in ((40, 4135), (79, 16381)):
        word = lift(m, word)
        assert len(word) == count == bound(2 * m - 1) and follow(2 * m - 1, word)
        assert not follow(2 * m - 1, word[:-1])
    for n in range(2, 82):  # the sizes of the corollary
        odd = n - 1
        while odd % 2 == 0:
            odd //= 2
        assert odd <= 39 or n >= 42 and n % 2 == 0, n
    return True


def least(n):
    """The least number of moves, from all the positions that can be reached. Two searches meet in the middle."""
    start = tuple((n - i, n - i) for i in range(n))
    seen, edge, steps = [{start}, {start[::-1]}], [{start}, {start[::-1]}], 0
    while not seen[0] & seen[1]:
        side = len(edge[1]) < len(edge[0])
        new = set()
        for s in edge[side]:
            for i in range(n - 1):
                (a, b), (c, d) = s[i], s[i + 1]
                for x, z in {(a, b), (b, a)}:
                    for y, w in {(c, d), (d, c)}:
                        if x != y:
                            new.add(s[:i] + ((min(y, z), max(y, z)), (min(x, w), max(x, w))) + s[i + 2:])
        edge[side] = new - seen[side]
        seen[side] |= new
        steps += 1
    return steps


def sgn(t):
    return (t > 0) - (t < 0)


def twice_psi(piles):
    return sum(sgn(u - v) for j, right in enumerate(piles) for left in piles[:j] for u in left for v in right)


def printed_formulas(top=5):
    """The change of Psi in one move, on all the pairs of piles with cards up to `top` and a third pile on either side."""
    formula = balance = True
    for x, z, y, w, u, v in product(range(1, top + 1), repeat=6):
        if x == y:
            continue
        rest = [(u, v)]
        before, after = [(x, z), (y, w)], [(y, z), (x, w)]
        twice = 2 * sgn(y - x) + sgn(z - x) - sgn(z - y) + sgn(y - w) - sgn(x - w)
        for piles, new in ((rest + before, rest + after), (before + rest, after + rest)):
            formula &= twice_psi(new) - twice_psi(piles) == twice
        events = (x == z) + (y == w) + (y == z) + (x == w)
        balance &= events <= 2 and twice >= -6 + events and (x > y or twice > -6 + events)
        if x > y:  # equality is the same as the condition of the paper on z and w
            balance &= (twice == -6 + events) == (y <= z <= x and y <= w <= x)
    ends = all(twice_psi([(n - i, n - i) for i in range(n)]) == 2 * n * (n - 1) for n in range(2, 30))
    return formula, balance and ends


def check(F):
    """The displayed formulas, the solution as it is printed, and the small values."""
    formula, balance = printed_formulas()
    F.exactly(r"a(n)\ge B(n)", r"a(n)\ge B(n)=\Bigl\lceil\frac{n(2n-1)}3\Bigr\rceil",
              balance and all(least(n) == bound(n) for n in range(2, 6)))
    F.exactly(r"a(2m-1)\le", r"a(2m-1)\le a(m)+(2m-1)(m-1)",
              forty() and all(bound(2 * m - 1) == bound(m) + (2 * m - 1) * (m - 1) for m in range(2, 500)))
    F.exactly(r"\Delta\Psi=", r"\Delta\Psi=\operatorname{sgn}(y-x)+\tfrac12\bigl(\operatorname{sgn}(z-x)-\operatorname{sgn}(z-y)\bigr)"
              r"+\tfrac12\bigl(\operatorname{sgn}(y-w)-\operatorname{sgn}(x-w)\bigr)", formula)
    F.exactly(r"-2n(n-1)\ge-3a", r"-2n(n-1)\ge-3a+\tfrac12\cdot2n", balance)
    for value in (1053, 1054, 4135, 16381):  # in forty()
        F.number(value, "the solutions for 40, 79 and 157 piles")
    F.number(bound(42), "the lower bound for 42 piles")
    for known in (39, 41, 81):  # Vaid 2026, and his Theorem 2 from n = 40
        F.limit(known, False)
    text = (Path(__file__).parent / "paper.tex").read_text(encoding="utf-8")
    printed = re.findall(r"\\smallskip\n(\{.*?\\par\})\n\\smallskip", text, re.S)
    assert [len(list(moves(part))) for part in printed] == [454, 150, 450]
    assert re.findall(r"[RW]\(\d+,\d+\)", "".join(printed)) == SOLUTIONS[40].split() and len(SOLUTIONS[40].split()) == 139


if __name__ == "__main__":
    assert printed_formulas() == (True, True)
    print("the inequality for one move holds for all the cards up to 5")
    for n in (24, 26):
        assert replay(n, SOLUTIONS[n]) == (n * (2 * n - 1) // 3, []) and bound(n) * 3 == n * (2 * n - 1)
        print(f"{n} piles: the solution has {bound(n)} moves, the same as the lower bound")
    assert forty()
    print("40 piles: the solution has 1054 moves, the same as the lower bound, and none can be left out")
    print("79 and 157 piles: the solutions that come from it have 4135 and 16381 moves, the same as the lower bound")
    for n in range(2, 7):
        value = least(n)
        assert value == bound(n) + (n == 6)
        print(f"{n} piles: least number of moves {value}, lower bound {bound(n)}")
