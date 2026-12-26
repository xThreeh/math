import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles209

namespace HamiltonSquares

open K209

theorem sqDec_209 : SqDec 209 :=
  sqDec_of_tables (k := 52) (by norm_num) (by norm_num) cyc pos hamilton K209.full

theorem sqDec_209_mul13_pow (r : ℕ) : SqDec (13 ^ r * 209) := sqDec_mul13_pow (by norm_num) sqDec_209 r

theorem sqDec_209_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 209)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_209 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_209_mul13_pow
open HamiltonSquares in
#print axioms sqDec_209_mul17
