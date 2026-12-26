import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles93

namespace HamiltonSquares

open K93

theorem sqDec_93 : SqDec 93 :=
  sqDec_of_tables (k := 23) (by norm_num) (by norm_num) cyc pos hamilton K93.full

theorem sqDec_93_mul13_pow (r : ℕ) : SqDec (13 ^ r * 93) := sqDec_mul13_pow (by norm_num) sqDec_93 r

theorem sqDec_93_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 93)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_93 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_93_mul13_pow
open HamiltonSquares in
#print axioms sqDec_93_mul17
