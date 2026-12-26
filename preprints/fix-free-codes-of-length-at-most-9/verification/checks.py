"""Checks of the paper: every way to choose the numbers of words of lengths 1 to 9 with Kraft sum 3/4 has a binary
fix-free code. It repeats the shared search and reads the codes of the remaining cases from codes.tsv.
It uses only Python.

    python checks.py          about one minute
"""
from fractions import Fraction
from pathlib import Path

L, TOTAL = 9, 384  # words of length l weigh 2^(9-l), and 3/4 is 384
FULL = (1 << 256) - 1
CODES = Path(__file__).with_name("codes.tsv")


def extensions(l, x, m):
    """The words of length m that begin or end with the word x of length l, as a mask."""
    out = 0
    for i in range(1 << (m - l)):
        out |= 1 << (x << (m - l) | i) | 1 << (i << l | x)
    return out


EXT = {(l, m): [extensions(l, x, m) for x in range(1 << l)] for l in range(1, L) for m in range(l + 1, L + 1)}


def choose(l, blocked):
    """The free word of length l that blocks the fewest longer words that were free; the smallest one in a tie."""
    best, least = None, 1 << 30
    for x in range(1 << l):
        if not blocked[l] >> x & 1:
            new = sum((EXT[l, m][x] & ~blocked[m]).bit_count() for m in range(l + 1, L + 1))
            if new < least:
                best, least = x, new
    return best


def is_fix_free(words):
    """Compares the texts: the words are different and none begins or ends another."""
    have = set(words)
    return len(have) == len(words) and not any(
        w[:k] in have or w[-k:] in have for w in words for k in range(1, len(w)))


def profile_of(words):
    return tuple(sum(len(w) == l for w in words) for l in range(1, L + 1))


class Search:
    """All the numbers (n1, ..., n9) at once. The words of each length are added one by one, and each choice looks only
    at the words that are already there, so the cases share the search."""

    def __init__(self, sample):
        self.count, self.missed, self.sampled, self.sample = 0, [], 0, sample

    def run(self):
        self.level(1, [0] * (L + 1), TOTAL, (), ())
        return self

    def level(self, l, blocked, left, profile, words):
        if l == L - 1:
            return self.last(blocked, left, profile, words)
        k = 0
        while True:
            self.level(l + 1, blocked, left, (*profile, k), words)
            left -= 1 << (L - l)
            if left < 0:
                return
            if blocked is not None:
                x = choose(l, blocked)
                if x is None:
                    blocked = None
                else:
                    blocked = [b | (1 << x if m == l else EXT[l, m][x] if m > l else 0) for m, b in enumerate(blocked)]
                    words = (*words, format(x, f"0{l}b"))
            k += 1

    def last(self, blocked, left, profile, words):
        """Words of length 8. A word x blocks 2x, 2x+1, x and 256+x among those of length 9, so four masks of 256 bits
        say, for all x at once, how many of the four are blocked already."""
        if blocked is None:
            for k in range(left // 2 + 1):
                self.count += 1
                self.missed.append((*profile, k, left - 2 * k))
            return
        nine = blocked[L]
        text = format(nine, "0512b")
        pair = [int(text[1::2], 2), int(text[0::2], 2)]           # 2x and 2x+1
        half = [nine & FULL | 1, nine >> 256 | 1 << 255]          # x and 256+x; 0 and 511 are counted in the pair
        free, room, k = ~blocked[8] & FULL, 512 - nine.bit_count(), 0
        while True:
            self.count += 1
            if room < left:
                self.missed.append((*profile, k, left))
            elif self.count % self.sample == 0:
                self.full_code((*profile, k, left), words)
            left -= 2
            if left < 0:
                return
            k += 1
            if not free:
                room = -1
                continue
            a, b, c, d = *pair, *half
            u, v, w, z = a ^ b, a & b, c ^ d, c & d
            for new, mask in enumerate((v & z, v & w | u & z, v | z | u & w, u | w, FULL)):
                if mask & free:
                    break
            mask &= free
            bit = mask & -mask
            x = bit.bit_length() - 1
            free ^= bit
            room -= new
            words = (*words, format(x, "08b"))
            pair = [a | bit, b | bit]
            pair[x & 1] |= 1 << (x >> 1) | 1 << (128 + (x >> 1))
            half = [c | bit, d | bit]
            half[x >> 7] |= 3 << (2 * x & 255)

    def full_code(self, profile, words):
        """Writes the whole code of this case and compares its words as texts."""
        nine = [y for y in (format(v, "09b") for v in range(512)) if not any(y.startswith(w) or y.endswith(w) for w in words)]
        code = [*words, *nine[:profile[-1]]]
        assert profile_of(code) == profile and is_fix_free(code), profile
        self.sampled += 1


def solutions(longest=L):
    """How many (n1, ..., nl), with l the greatest length, have Kraft sum 3/4, counted apart from the search."""
    total = 3 << (longest - 2)
    ways = [1] + [0] * total
    for l in range(1, longest + 1):
        for s in range(1 << (longest - l), total + 1):
            ways[s] += ways[s - (1 << (longest - l))]
    return ways[total]


def starts():
    """How many choices of (n1, ..., n5) have Kraft sum at most 3/4."""
    ways = [1] + [0] * TOTAL
    for l in range(1, 6):
        for s in range(1 << (L - l), TOTAL + 1):
            ways[s] += ways[s - (1 << (L - l))]
    return sum(ways)


def stored():
    """The codes of codes.tsv, each compared with its numbers and checked as texts."""
    out = {}
    for line in CODES.read_text(encoding="utf-8").splitlines():
        numbers, code = line.split("\t")
        profile, words = tuple(map(int, numbers.split(","))), code.split()
        assert profile_of(words) == profile and is_fix_free(words), profile
        assert sum(n << (L - l) for l, n in enumerate(profile, 1)) == TOTAL, profile
        out[profile] = words
    return out


def words_with_one(length):
    """With the word 0 in the code, how many words of this length can still be used."""
    return sum(not (w.startswith("0") or w.endswith("0")) for w in (format(v, f"0{length}b") for v in range(1 << length)))


def shared_words(profile):
    """The words of lengths 1 to 8 that the shared search chooses for one case, or None if no word is left."""
    blocked, words = [0] * (L + 1), []
    for l in range(1, L):
        for _ in range(profile[l - 1]):
            x = choose(l, blocked)
            if x is None:
                return None
            blocked = [b | (1 << x if m == l else EXT[l, m][x] if m > l else 0) for m, b in enumerate(blocked)]
            words.append(format(x, f"0{l}b"))
    return words


def blocked_nine(words):
    """How many words of length 9 begin or end with one of these words."""
    return sum(any(y.startswith(w) or y.endswith(w) for w in words) for y in (format(v, "09b") for v in range(512)))


def lists_of_lengths():
    """Numbers of words, with whether their Kraft sum is at most 3/4, on both sides of the bound."""
    for seed in range(400):
        n = [(seed * (7 * l + 3) + seed // 3) % (l + 1) if l > 2 else seed >> l & 1 for l in range(1, L + 1)]
        yield [{"n": lambda l, n=n: n[l - 1]}], sum(k * Fraction(1, 2 ** l) for l, k in enumerate(n, 1)) <= Fraction(3, 4)


def shortfall(profile):
    """How many words of length 9 the shared search is short of, or None if it stops at an earlier length."""
    words = shared_words(profile)
    return None if words is None else profile[-1] - 512 + blocked_nine(words)


EXAMPLE = (0, 0, 0, 8, 0, 0, 2, 0, 120)


def check(F):
    search, codes, total = Search(20000).run(), stored(), solutions()
    assert search.count == total and set(search.missed) == set(codes) and len(search.missed) == len(codes)
    assert not is_fix_free(["01", "0110"]) and not is_fix_free(["10", "0110"]) and not is_fix_free(["01", "01"])
    assert all(words_with_one(m) == 2 ** (m - 2) for m in range(2, L + 1))
    found, stored_words = shared_words(EXAMPLE), codes[EXAMPLE][:10]
    assert 512 - blocked_nine(found) == EXAMPLE[-1] - 1 and 512 - blocked_nine(stored_words) >= EXAMPLE[-1]
    short = sum(shortfall(p) == 1 for p in search.missed)
    assert short == 2 and all(shortfall(p) in (None, 1) for p in search.missed)
    F.number(blocked_nine(found), "words of length 9 blocked in the example by the shared search")
    F.number(blocked_nine(stored_words), "words of length 9 blocked in the example by the stored code")
    for w in found + stored_words:
        F.number(int(w), "a word of the example")
    F.number(search.sample, "one of this many codes of the search is written whole")
    F.iff(r"\le384", lists_of_lengths())
    F.number(solutions(8), "the same number for lengths up to 8")
    F.number(total, "choices of the numbers of words with Kraft sum 3/4")
    F.number(len(codes), "cases that the shared search misses")
    F.number(starts(), "choices for lengths 1 to 5")
    return search


if __name__ == "__main__":
    class Show:
        @staticmethod
        def number(value, why):
            print(f"{value:>9}  {why}")

        @staticmethod
        def iff(formula, cases):
            pass

    found = check(Show)
    print(f"{found.sampled:>9}  codes written whole and compared word by word")
    print("every case has a fix-free code")
