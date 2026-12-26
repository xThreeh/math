import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles145

namespace HamiltonSquares

open K145

theorem sqDec_145 : SqDec 145 :=
  sqDec_of_tables (k := 36) (by norm_num) (by norm_num) cyc pos hamilton K145.full

theorem sqDec_145_mul13_pow (r : ℕ) : SqDec (13 ^ r * 145) := sqDec_mul13_pow (by norm_num) sqDec_145 r

theorem sqDec_145_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 145)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_145 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_145_mul13_pow
open HamiltonSquares in
#print axioms sqDec_145_mul17
