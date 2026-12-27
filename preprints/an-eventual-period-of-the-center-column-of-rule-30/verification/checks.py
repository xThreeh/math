"""The computation of the paper, repeated in Python 3 without other packages (about half a minute).

    python checks.py
"""
N, BLOCK, PARTS, STEPS, KIT_CELLS, KIT_BLOCK = 262144, 40, 129, 2048, 16384, 26


def center(n: int) -> bytes:
    """The first n cells of the center column. Row t is a number whose digit t is the center."""
    row, out = 1, bytearray(n)
    for t in range(n):
        out[t] = row >> t & 1
        row ^= row << 1 | row << 2
    return bytes(out)


def rule(a: int, b: int, c: int) -> int:
    return a ^ (b | c)


def by_definition(n: int) -> bytes:
    """The same cells from the definition, cell by cell."""
    row, out = {0: 1}, []
    for t in range(n):
        out.append(row.get(0, 0))
        row = {i: rule(row.get(i - 1, 0), row.get(i, 0), row.get(i + 1, 0)) for i in range(-t - 1, t + 2)}
    return bytes(out)


def tests() -> None:
    c = center(PARTS * STEPS)
    assert len(c) == 264192 >= N + BLOCK
    assert c[:300] == by_definition(300)
    print(f"the block of {BLOCK} cells at {N} occurs first at {c.find(c[N:N + BLOCK])}")
    assert c.find(c[N:N + BLOCK]) == N
    assert c.find(c[N:N + 5]) < N, "a block of 5 cells has to occur earlier"
    assert c.find(c[4096:4096 + 5]) < 4096 == c.find(c[4096:4096 + BLOCK])
    blocks = {c[i:i + KIT_BLOCK] for i in range(KIT_CELLS - KIT_BLOCK + 1)}
    print(f"different blocks of {KIT_BLOCK} cells in the first {KIT_CELLS}: {len(blocks)}")
    assert len(blocks) == 16359


def step(r: int) -> int:
    """One step on the digits of a row, from the rule."""
    bit = lambda k: r >> k & 1 if k >= 0 else 0
    return sum(rule(bit(k - 1), bit(k), bit(k + 1)) << k for k in range(r.bit_length() + 2))


def check(F) -> None:
    """The displayed formula and the numbers of paper.tex."""
    tests()
    F.exactly(r"r\mapsto 2r\oplus", r"r\mapsto 2r\oplus\bigl(r\vee\lfloor r/2\rfloor\bigr),",
              all(2 * r ^ (r | r // 2) == step(r) for r in range(5000)))
    for value, why in ((N, "the block, in tests()"), (N + 1, "the altered statement"), (PARTS * STEPS, "129 parts of 2048 steps"),
                       (KIT_CELLS, "the catalog of the kit"), (16359, "different blocks of 26 cells, in tests()"), (4096, "the smaller version, in tests()"),
                       (STEPS, "steps of a part"), (PARTS, "parts")):
        F.number(value, why)
    F.limit(10 ** 9, computed=False)


if __name__ == "__main__":
    tests()
