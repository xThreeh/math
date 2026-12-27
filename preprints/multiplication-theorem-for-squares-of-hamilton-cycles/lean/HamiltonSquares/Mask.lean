/-! The neighbours of a vertex as the bits of one number, so that the kernel checks a whole row with one comparison. -/

namespace HamiltonSquares

/-- The bits of `u` and of its neighbours in the squares of the first `s` cycles: the vertices at distance 1 or 2 from
it. `cyc s i` is the vertex at place `i` of cycle `s` and `pos s v` the place of `v`. -/
def mask (cyc pos : Nat → Nat → Nat) (N u : Nat) : Nat → Nat
  | 0 => 1 <<< u
  | s + 1 => mask cyc pos N u s |||
      (1 <<< cyc s ((pos s u + 1) % N) ||| 1 <<< cyc s ((pos s u + 2) % N) |||
        (1 <<< cyc s ((pos s u + (N - 2)) % N) ||| 1 <<< cyc s ((pos s u + (N - 1)) % N)))

end HamiltonSquares
