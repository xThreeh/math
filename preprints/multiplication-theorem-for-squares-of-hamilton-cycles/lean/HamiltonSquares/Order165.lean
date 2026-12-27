import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles165

namespace HamiltonSquares

open K165

theorem sqDec_165 : SqDec 165 :=
  sqDec_of_tables (k := 41) (by norm_num) (by norm_num) cyc pos hamilton K165.full

theorem sqDec_165_mul13_pow (r : ℕ) : SqDec (13 ^ r * 165) := sqDec_mul13_pow (by norm_num) sqDec_165 r

theorem sqDec_165_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 165)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_165 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_165_mul13_pow
open HamiltonSquares in
#print axioms sqDec_165_mul17
