import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Real.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Data.HashMap
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section

open Finset

namespace ConvexPentagons

/-- No three points of the set lie on a line. -/
def GeneralPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ T ⊆ S, T.card = 3 → ¬ Collinear ℝ (T : Set (ℝ × ℝ))

open Classical in
/-- The number of subsets of five points in convex position. -/
noncomputable def pentagons (S : Finset (ℝ × ℝ)) : ℕ :=
  ((S.powersetCard 5).filter fun T : Finset (ℝ × ℝ) => ConvexIndependent ℝ (Subtype.val : ↥(T : Set (ℝ × ℝ)) → ℝ × ℝ)).card

end ConvexPentagons

end

section

attribute [-instance] NPow.toPow

namespace ConvexPentagons

def ones : UInt64 := 0x0101010101010101

def high : UInt64 := 0x8080808080808080

def seven : UInt64 := 0x7f7f7f7f7f7f7f7f

/-- Replaces every number above 127 by 127. -/
@[inline] def sat (s : UInt64) : UInt64 := (s ||| (((s &&& high) >>> 7) * 127)) &&& seven

/-- The top bit of each place says whether the number of `x` is at least the one of `k`. -/
@[inline] def less (x k : UInt64) : UInt64 := (x ||| high) - k

/-- The number of ones. -/
@[inline] def pop (x : UInt64) : UInt64 :=
  let y : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let z : UInt64 := (y &&& (0x3333333333333333 : UInt64)) + ((y >>> 2) &&& (0x3333333333333333 : UInt64))
  let t : UInt64 := (z + (z >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (t * ones) >>> 56

/-- The smaller number in each place. -/
@[inline] def minw (x y : UInt64) : UInt64 :=
  let m : UInt64 := ((less x y &&& high) >>> 7) * 127
  (y &&& m) ||| (x &&& (m ^^^ seven))

@[inline] def byte (w : UInt64) (j : Nat) : UInt64 := (w >>> (8 * j).toUInt64) &&& 255

/-- `g lo, …, g (lo + k - 1)` in the lowest places, below what `acc` has. -/
@[specialize] def pack (g : Nat → UInt64) (lo : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc => pack g lo k (acc * 256 + g (lo + k))

/-- Thirty-two numbers below 128. -/
structure Row where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64

def full : Row := ⟨seven, seven, seven, seven⟩

instance : Inhabited Row := ⟨full⟩

@[inline] def Row.min (r : Row) : UInt64 :=
  let z : UInt64 := minw (minw r.w0 r.w1) (minw r.w2 r.w3)
  let z : UInt64 := minw z (z >>> 32)
  let z : UInt64 := minw z (z >>> 16)
  minw z (z >>> 8) &&& 127

@[inline] def Row.at (r : Row) (j : Nat) : UInt64 :=
  if j < 8 then byte r.w0 j else if j < 16 then byte r.w1 (j - 8) else if j < 24 then byte r.w2 (j - 16) else byte r.w3 (j - 24)

@[inline] def Row.add (r q : Row) : Row := ⟨sat (r.w0 + q.w0), sat (r.w1 + q.w1), sat (r.w2 + q.w2), sat (r.w3 + q.w3)⟩

@[inline] def Row.sub (r q : Row) : Row := ⟨r.w0 - q.w0, r.w1 - q.w1, r.w2 - q.w2, r.w3 - q.w3⟩

@[inline] def Row.splat (m : UInt64) : Row := let k := m * ones; ⟨k, k, k, k⟩

@[inline] def Row.inf (r q : Row) : Row := ⟨minw r.w0 q.w0, minw r.w1 q.w1, minw r.w2 q.w2, minw r.w3 q.w3⟩

@[inline] def Row.of (g : Nat → UInt64) : Row := ⟨pack g 0 8 0, pack g 8 8 0, pack g 16 8 0, pack g 24 8 0⟩

/-- The list of values of a function as an array. -/
@[inline] def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := Array.ofFn (n := n) fun i => f i.val

/-- Points `0, …, n - 1` with their orientations, the number of convex pentagons and, for each point, how many use it.
The bit `x` of `pos a b` says that `a b x` turns left. -/
structure Conf where
  n : Nat
  tot : Nat
  pos : Array (Array Nat)
  deg : Array Nat
deriving Inhabited

@[inline] def Conf.P (c : Conf) (a b : Nat) : Nat := (c.pos.getD a #[]).getD b 0

/-- The bits of `a` that `b` does not have. -/
@[inline] def without (a b : Nat) : Nat := a ^^^ (a &&& b)

@[inline] def bit (m i : Nat) : Nat := (m >>> i) &&& 1

/-- The place of the triple `i < j < k` among those of five points. -/
def place (i j k : Nat) : Nat := k * (k - 1) * (k - 2) / 6 + j * (j - 1) / 2 + i

/-- The orientation of three of five points, from the ten bits `m`. -/
def look (m i j k : Nat) : Bool :=
  if i < j then
    if j < k then m.testBit (place i j k) else if i < k then !m.testBit (place i k j) else m.testBit (place k i j)
  else
    if i < k then !m.testBit (place j i k) else if j < k then m.testBit (place j k i) else !m.testBit (place k j i)

def orders : List (List Nat) :=
  let r := List.range 5
  r.flatMap fun a => r.flatMap fun b => r.flatMap fun c => r.flatMap fun d => r.flatMap fun e =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e then [[a, b, c, d, e]] else []

def cornerBits (m : Nat) : List Nat → Bool
  | [a, b, c, d, e] => look m a b c && look m a b d && look m a b e && look m a c d && look m a c e && look m a d e &&
      look m b c d && look m b c e && look m b d e && look m c d e
  | _ => false

/-- Do the orientations `m` of five points make a convex pentagon? -/
def isPent (m : Nat) : Bool := orders.any (cornerBits m)

def pentTable : Array Bool := tab 1024 isPent

/-- Can four points with the orientations `v` be in a convex pentagon? -/
def isQuad (v : Nat) : Bool := (List.range 64).any fun w => pentTable.getD (v + 16 * w) false

def quadTable : Array Bool := tab 16 isQuad

/-- The sublists of length `k`. -/
def subs {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => subs (k + 1) l ++ (subs k l).map (a :: ·)

structure Quad where

  a : Nat

  b : Nat

  c : Nat

  d : Nat

  v : Nat

def Conf.quad (c : Conf) : List Nat → Option Quad
  | [x, y, z, t] =>
    let v := bit (c.P x y) z + 2 * bit (c.P x y) t + 4 * bit (c.P x z) t + 8 * bit (c.P y z) t
    if quadTable.getD v false then some ⟨x, y, z, t, v⟩ else none
  | _ => none

def Conf.quads (c : Conf) : List Quad := (subs 4 (List.range c.n)).filterMap c.quad

/-- Is the quadruple a convex pentagon with the new point, whose orientations are `o`? -/
@[inline] def Quad.pent (o : Array Nat) (q : Quad) : Bool :=
  let x := o.getD q.a 0
  let y := o.getD q.b 0
  pentTable.getD (q.v + 16 * (bit x q.b + 2 * bit x q.c + 4 * bit y q.c + 8 * bit x q.d + 16 * bit y q.d +
    32 * bit (o.getD q.c 0) q.d)) false

@[inline] def Quad.has (i : Nat) (q : Quad) : Bool := q.a == i || q.b == i || q.c == i || q.d == i

/-- The configuration with a new point `n`: the bit `x` of `o a` says that `a x n` turns left. -/
def Conf.extend (c : Conf) (o : Array Nat) (ps : List Quad) : Conf :=
  let n := c.n
  { n := n + 1
    tot := c.tot + ps.length
    pos := tab (n + 1) fun a => tab (n + 1) fun b =>
      if a == b then 0 else
      if a == n then o.getD b 0 else
      if b == n then without (without (2 ^ n - 1) (2 ^ a)) (o.getD a 0) else
      c.P a b + bit (o.getD a 0) b * 2 ^ n
    deg := tab (n + 1) fun i => if i == n then ps.length else c.deg.getD i 0 + ps.countP (Quad.has i) }

/-- The possible positions of the new point as seen from `a`. -/
def Conf.options (c : Conf) (a : Nat) : Array Nat :=
  let u := without (2 ^ c.n - 1) (2 ^ a)
  tab (2 * (c.n - 1)) fun i =>
    let f := i / 2
    let f := if f < a then f else f + 1
    if i % 2 == 0 then without u (c.P a f) else c.P a f

/-- What the position of the new point as seen from one end of a segment says about the quadrilaterals with that diagonal. -/
structure Side where
  m : UInt64
  k : UInt64
  t : UInt64
  z0 : UInt64
  z1 : UInt64
  o0 : UInt64
  o1 : UInt64
deriving Inhabited

/-- Four masks of sixteen bits in a word. -/
@[specialize] def pack4 (g : Nat → UInt64) (lo : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc => pack4 g lo k (acc * 65536 + g (lo + k))

/-- Which of the points `xs` are in `A`. -/
def inside (xs : Array Nat) (A lo : Nat) : UInt64 := pack4 (fun k => if A.testBit (xs.getD k 64) then 65535 else 0) lo 4 0

/-- Bits of `v` in `a` and in `x`, or in neither. -/
@[inline] def even (v a x : UInt64) : UInt64 :=
  let b := v &&& a
  let n := v ^^^ b
  (b &&& x) ||| (n ^^^ (n &&& x))

def leftSide (xs : Array Nat) (v0 v1 : UInt64) (l r L R A : Nat) : Side :=
  let a := pack4 (fun _ => A.toUInt64) 0 4 0
  let x0 := inside xs A 0
  let x1 := inside xs A 4
  let b := A.testBit r
  let k := (if b then without R A ||| 2 ^ l else (A &&& L) ||| 2 ^ l).toUInt64
  let b0 := v0 &&& a
  let b1 := v1 &&& a
  ⟨A.toUInt64, k, if b then 0 else k, b0 ^^^ (b0 &&& x0), b1 ^^^ (b1 &&& x1), even v0 a x0, even v1 a x1⟩

def rightSide (xs : Array Nat) (v0 v1 : UInt64) (B : Nat) : Side :=
  let a := pack4 (fun _ => B.toUInt64) 0 4 0
  let x0 := inside xs B 0
  let x1 := inside xs B 4
  ⟨B.toUInt64, 0, 0, (v0 ^^^ (v0 &&& a)) &&& x0, (v1 ^^^ (v1 &&& a)) &&& x1, even v0 a x0, even v1 a x1⟩

/-- The number of quadrilaterals with the diagonal that make a pentagon with the new point; 127 if there is no such point
or there are more than `cap`. -/
@[inline] def count (cap : UInt64) (a b : Side) : UInt64 :=
  if b.m &&& a.k == a.t then
    let c := pop ((a.z0 &&& b.o0) ||| (a.o0 &&& b.z0)) + pop ((a.z1 &&& b.o1) ||| (a.o1 &&& b.z1))
    if c ≤ cap then c else 127
  else 127

/-- The counts of a segment, less the minimum of each row and of each column. -/
structure Pair where
  rows : Array Row
  cols : Array Row
  ul : Row
  ur : Row
deriving Inhabited

def Conf.pair (c : Conf) (ops : Array (Array Nat)) (cap : UInt64) (l r : Nat) : Pair :=
  let no := 2 * (c.n - 1)
  let L := c.P l r
  let R := c.P r l
  let xs := ((List.range c.n).filter fun x => L.testBit x).toArray
  let g := fun k => if k < xs.size then (without (c.P r (xs.getD k 64) &&& R) (c.P l (xs.getD k 64))).toUInt64 else 0
  let v0 := pack4 g 0 4 0
  let v1 := pack4 g 4 4 0
  let ls := (ops.getD l #[]).map (leftSide xs v0 v1 l r L R)
  let rs := (ops.getD r #[]).map (rightSide xs v0 v1)
  let raw := tab no fun i => let a := ls.getD i default; Row.of fun j => if j < no then count cap a (rs.getD j default) else 127
  let ul := Row.of fun i => (raw.getD i full).min
  let r1 := tab no fun i => (raw.getD i full).sub (.splat (ul.at i))
  let ur := r1.foldl Row.inf full
  let r2 := tab no fun i => (r1.getD i full).sub ur
  ⟨r2, tab no fun j => .of fun i => (r2.getD i full).at j, ul, ur⟩

/-- Which end of the segment goes first: the one with fewer points on the left. -/
def Conf.first (c : Conf) (a b : Nat) : Bool :=
  let q := fun a b => decide ((pop (c.P a b).toUInt64).toNat * 2 ≤ c.n - 2)
  if a < b then q a b else !q b a

def Conf.pairs (c : Conf) (ops : Array (Array Nat)) (cap : UInt64) : Array (Array Pair) :=
  tab c.n fun a => tab c.n fun b => if a != b && c.first a b then c.pair ops cap a b else default

/-- For each position seen from `a`, what it adds to the positions seen from the others. -/
def Conf.table (c : Conf) (ps : Array (Array Pair)) : Array (Array (Array Row)) :=
  tab c.n fun a => tab (2 * (c.n - 1)) fun i => tab c.n fun b =>
    if a == b then full else
    if c.first a b then ((ps.getD a #[]).getD b default).rows.getD i full else ((ps.getD b #[]).getD a default).cols.getD i full

def Conf.unary (c : Conf) (ps : Array (Array Pair)) (a : Nat) : Row :=
  (List.range c.n).foldl (fun r b => if a == b then r else
    r.add (if c.first a b then ((ps.getD a #[]).getD b default).ul else ((ps.getD b #[]).getD a default).ur)) ⟨0, 0, 0, 0⟩

/-- The points still without a position: the cost of each position, less the minimum, which goes to the sum. -/
inductive Vars where
  | dead
  | nil (s : UInt64)
  | cons (b : Nat) (s w0 w1 w2 w3 : UInt64) (t : Vars)

@[inline] def Vars.sum : Vars → UInt64
  | .dead => 0
  | .nil s => s
  | .cons _ s _ _ _ _ _ => s

@[inline] def Vars.push (b : Nat) (r : Row) (k : UInt64) : Vars → Vars
  | .dead => .dead
  | t => .cons b t.sum (r.w0 - k) (r.w1 - k) (r.w2 - k) (r.w3 - k) t

def begin (U : Nat → Row) (cap : UInt64) : List Nat → UInt64 → Vars
  | [], s => .nil s
  | b :: t, s =>
    let r := U b
    let m := r.min
    if s + m ≤ cap then Vars.push b r (m * ones) (begin U cap t (s + m)) else .dead

/-- The point `a` takes the position with the row `W`. -/
def build (W : Array Row) (cap : UInt64) (a : Nat) : Vars → UInt64 → Vars
  | .dead, _ => .dead
  | .nil _, s => .nil s
  | .cons b _ w0 w1 w2 w3 t, s =>
    if b == a then build W cap a t s else
    let r := Row.add ⟨w0, w1, w2, w3⟩ (W.getD b full)
    let m := r.min
    if s + m ≤ cap then Vars.push b r (m * ones) (build W cap a t (s + m)) else .dead

@[inline] def many (k w : UInt64) : UInt64 := ((((w + k) &&& high) >>> 7) * ones) >>> 56

/-- The point with the fewest positions left. -/
def pick (k : UInt64) (best : UInt64) (a : Nat) : Vars → Nat
  | .cons b _ w0 w1 w2 w3 t =>
    let c := 32 - (many k w0 + many k w1 + many k w2 + many k w3)
    if c < best then pick k c b t else pick k best a t
  | _ => a

def get (a : Nat) : Vars → Option Row
  | .cons b _ w0 w1 w2 w3 t => if b == a then some ⟨w0, w1, w2, w3⟩ else get a t
  | _ => none

inductive Choice where
  | nil
  | cons (a i : Nat) (t : Choice)

def Choice.find (b : Nat) : Choice → Nat
  | .nil => 0
  | .cons a i t => if a == b then i else t.find b

/-- Does `f` at the first `k` places of `w` with a number up to `m`. -/
@[specialize] def each {σ : Type} (f : Nat → UInt64 → σ → σ) (m : UInt64) : Nat → Nat → UInt64 → σ → σ
  | 0, _, _, x => x
  | k + 1, o, w, x => each f m k (o + 1) (w >>> 8) (if w &&& 255 ≤ m then f o (w &&& 255) x else x)

/-- Does `leaf` at every choice of positions with bound up to `cap`. -/
@[specialize] def solve {σ : Type} (W : Array (Array (Array Row))) (cap : UInt64) (leaf : Choice → σ → σ) (fail : σ → σ) :
    Nat → Vars → Choice → σ → σ
  | _, .dead, _, x => x
  | _, .nil _, ch, x => leaf ch x
  | 0, .cons .., _, x => fail x
  | k + 1, .cons b s w0 w1 w2 w3 t, ch, x =>
    let v := Vars.cons b s w0 w1 w2 w3 t
    let m := cap - s
    let a := pick ((127 - m) * ones) 99 0 v
    match get a v with
    | none => fail x
    | some r =>
      let Wa := W.getD a #[]
      let f := fun i q x => solve W cap leaf fail k (build (Wa.getD i #[]) cap a v (s + q)) (.cons a i ch) x
      each f m 8 24 r.w3 (each f m 8 16 r.w2 (each f m 8 8 r.w1 (each f m 8 0 r.w0 x)))

/-- Can `n` points with `t` pentagons and a point of degree `d` get `k` more points within `T` pentagons? -/
def feasible (T : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, t, _ => decide (t ≤ T)
  | k + 1, n, t, d => let d := max d ((5 * t + (n - 5)) / (n - 4)); feasible T k (n + 1) (t + d) d

@[specialize] def grow (f : Nat → Bool) : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => if f (d + 1) then grow f k (d + 1) else d

/-- `f 0 + … + f (n - 1)`. -/
@[specialize] def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- A number that does not depend on the labels, to choose among the points of largest degree. -/
def Conf.tie (c : Conf) (i : Nat) : Nat :=
  sumTo (fun q => if q == i then 0 else
    let l := (pop (c.P i q).toUInt64).toNat
    let v := c.deg.getD q 0 * 67 + l * (c.n - 2 - l)
    v * v) c.n

/-- Is the last point of `c` the one to remove, or tied with it? -/
def Conf.last (c : Conf) : Bool :=
  let p := c.n - 1
  let d := c.deg.getD p 0
  (List.range c.n).all fun i => let d' := c.deg.getD i 0; decide (d' < d) || (d' == d && decide (c.tie i ≤ c.tie p))

/-- What the search of one more point needs: the largest twice-degree, the positions, the costs and the start. -/
structure Setup where
  cap : UInt64
  ops : Array (Array Nat)
  W : Array (Array (Array Row))
  v : Vars

def Conf.setup (c : Conf) (d : Nat) : Setup :=
  let cap := (2 * d).toUInt64
  let ops := tab c.n c.options
  let ps := c.pairs ops (if cap ≤ 127 then cap else 127)
  ⟨cap, ops, c.table ps, begin (c.unary ps) cap (List.range c.n) 0⟩

/-- Does `next` at every configuration with one more point, of largest degree, that can reach `N` points with `T` pentagons. -/
@[specialize] def expand {σ : Type} (T N : Nat) (next : Conf → σ → σ) (fail : σ → σ) (c : Conf) (x : σ) : σ :=
  let n := c.n
  let lo := (List.range n).foldl (fun m i => max m (c.deg.getD i 0)) 0
  let f := fun d => feasible T (N - (n + 1)) (n + 1) (c.tot + d) d
  if n > 16 then fail x else
  if !f lo then x else
  let d := grow f 200 lo
  if f (d + 1) || d > 1000 then fail x else
  let u := c.setup d
  let qs := Thunk.mk fun _ => c.quads
  let leaf := fun ch x =>
    let o := tab n fun b => (u.ops.getD b #[]).getD (Choice.find b ch) 0
    let e := c.extend o (qs.get.filter (Quad.pent o))
    if e.last then next e x else x
  solve u.W u.cap leaf fail n u.v .nil x

/-- The point `i` of `d` is the point `σ i` of `c`, after a reflection if `m`. -/
def same (c d : Conf) (σ : Array Nat) (m : Bool) : Bool :=
  let r := List.range c.n
  d.n == c.n && d.tot == c.tot && decide ((r.map (σ.getD · 0)).Nodup) && r.all fun a =>
    let a' := σ.getD a 0
    decide (a' < c.n) && d.deg.getD a 0 == c.deg.getD a' 0 && r.all fun b =>
      let b' := σ.getD b 0
      a == b || (let x := d.P a b; let y := c.P a' b'
        decide (y < 2 ^ c.n) && !y.testBit a' && !y.testBit b' &&
        r.all fun i => i == a || i == b || (x.testBit i == (y.testBit (σ.getD i 0) != m)))

/-- A name for `c` that does not depend on the labels, the points in the order of that name, and if it is reflected.
Nothing is proved about it: `same` checks what comes out of it. -/
def canon (c : Conf) : UInt64 × Array Nat × Bool := Id.run do
  let n := c.n
  let lam := tab (n * n) fun i => pop (c.P (i / n) (i % n)).toUInt64
  let mut best : Option (UInt64 × Array Nat × Bool) := none
  for m in [false, true] do
    let l := fun a b => if m then lam.getD (b * n + a) 0 else lam.getD (a * n + b) 0
    for h in [0:n] do
      if (List.range n).any fun x => x != h && l h x == 0 then
        let mut σ := (Array.replicate n 0).set! 0 h
        for x in [0:n] do
          if x != h then σ := σ.set! (n - 1 - (l h x).toNat) x
        let mut key : UInt64 := 14695981039346656037
        for a in [0:n] do
          for b in [a+1:n] do
            key := (key ^^^ l (σ.getD a 0) (σ.getD b 0)) * 1099511628211
            key := key ^^^ (key >>> 29)
        match best with
        | none => best := some (key, σ, m)
        | some (k, _, _) => if key < k then best := some (key, σ, m)
  return best.getD (0, #[], false)

/-- The configurations found, without repetitions. -/
structure Found where
  names : Std.HashMap UInt64 (Nat × Array Nat × Bool) := {}
  list : Array Conf := #[]
  ok : Bool := true

@[inline] def Found.fail (x : Found) : Found := { x with ok := false }

/-- Is `c` equal to the one with number `i`? -/
def Found.has (x : Found) (c : Conf) (σ : Array Nat) (m : Bool) (e : Nat × Array Nat × Bool) : Bool :=
  let (i, σ', m') := e
  if h : i < x.list.size then
    let inv := (List.range c.n).foldl (fun v j => v.set! (σ.getD j 0) (σ'.getD j 0)) (Array.replicate c.n 0)
    same x.list[i] c inv (m != m')
  else false

def Found.add (c : Conf) (x : Found) : Found :=
  let (key, σ, m) := canon c
  match x.names[key]? with
  | some e => if x.has c σ m e then x else x.fail
  | none =>
    let ⟨names, list, ok⟩ := x
    ⟨names.insert key (list.size, σ, m), list.push c, ok⟩

/-- The configurations with one more point. -/
def level (T N : Nat) (L : Array Conf) : Found := L.foldl (fun x c => expand T N Found.add Found.fail c x) {}

/-- No set of `N` points with at most `T` pentagons grows from `L`; `k` is the number of points left. -/
def search (T N : Nat) : Nat → Array Conf → Bool
  | 0, L => L.isEmpty
  | k + 1, L => let x := level T N L; x.ok && search T N k x.list

/-- Three points. -/
def start : Conf := ⟨3, 0, #[#[0, 4, 0], #[0, 0, 1], #[2, 0, 0]], #[0, 0, 0]⟩

/-- The configurations with `k + 3` points. -/
def grown (T N : Nat) : Nat → Found
  | 0 => { list := #[start] }
  | k + 1 =>
    let x := grown T N k
    if x.ok then level T N x.list else x

/-- The configurations whose number is `i` modulo `m`. -/
def block (m i : Nat) (L : Array Conf) : Array Conf :=
  (((List.range L.size).filter fun j => j % m == i).map fun j => L.getD j default).toArray

/-- Part `i` of `m` of the search, from the configurations with `k + 3` points. -/
def part (T N k m i : Nat) : Bool :=
  let x := grown T N k
  x.ok && search T N (N - (k + 3)) (block m i x.list)

end ConvexPentagons

end

section

open Finset

namespace ConvexPentagons

variable {ι : Type*} [DecidableEq ι] {s : ι → ι → ι → Bool} {N T : ℕ}

/-- If the parts of the search with 17 points and 181 pentagons find nothing, 17 points in general position have at least
182 convex pentagons. -/
theorem seventeen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) (S : Finset (ℝ × ℝ))
    (hS : GeneralPosition S) (hc : S.card = 17) : 182 ≤ pentagons S := by
  sorry

/-- With the same search, 18 points in general position have at least 252 convex pentagons. -/
theorem eighteen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) (S : Finset (ℝ × ℝ))
    (hS : GeneralPosition S) (hc : S.card = 18) : 252 ≤ pentagons S := by
  sorry

/-- The least number of convex pentagons of `n` points in general position is `v`. -/
def Least (n v : ℕ) : Prop :=
  IsLeast {t | ∃ S : Finset (ℝ × ℝ), GeneralPosition S ∧ S.card = n ∧ pentagons S = t} v

/-- If the parts of the search find nothing, the minimum with 17 points is 182. -/
theorem value_seventeen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) : Least 17 182 := by
  sorry

/-- With the same search, the minimum with 18 points is 252. -/
theorem value_eighteen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) : Least 18 252 := by
  sorry

/-- With the same search, 19 points in general position have at least 342 convex pentagons. -/
theorem nineteen {k m : ℕ} (hk : k ≤ 14) (hm : 0 < m) (h : ∀ i < m, part 181 17 k m i = true) (S : Finset (ℝ × ℝ))
    (hS : GeneralPosition S) (hc : S.card = 19) : 342 ≤ pentagons S := by
  sorry

end ConvexPentagons

end
