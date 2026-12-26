import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles133

namespace HamiltonSquares

open K133

theorem sqDec_133 : SqDec 133 :=
  sqDec_of_tables (k := 33) (by norm_num) (by norm_num) cyc pos hamilton K133.full

theorem sqDec_133_mul13_pow (r : ℕ) : SqDec (13 ^ r * 133) := sqDec_mul13_pow (by norm_num) sqDec_133 r

theorem sqDec_133_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 133)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_133 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_133_mul13_pow
open HamiltonSquares in
#print axioms sqDec_133_mul17
