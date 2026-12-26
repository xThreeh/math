import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles253

namespace HamiltonSquares

open K253

theorem sqDec_253 : SqDec 253 :=
  sqDec_of_tables (k := 63) (by norm_num) (by norm_num) cyc pos hamilton K253.full

theorem sqDec_253_mul13_pow (r : ℕ) : SqDec (13 ^ r * 253) := sqDec_mul13_pow (by norm_num) sqDec_253 r

theorem sqDec_253_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 253)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_253 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_253_mul13_pow
open HamiltonSquares in
#print axioms sqDec_253_mul17
