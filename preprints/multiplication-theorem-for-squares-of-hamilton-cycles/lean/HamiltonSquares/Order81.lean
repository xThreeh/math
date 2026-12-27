import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles81

namespace HamiltonSquares

open K81

theorem sqDec_81 : SqDec 81 :=
  sqDec_of_tables (k := 20) (by norm_num) (by norm_num) cyc pos hamilton K81.full

theorem sqDec_81_mul13_pow (r : ℕ) : SqDec (13 ^ r * 81) := sqDec_mul13_pow (by norm_num) sqDec_81 r

theorem sqDec_81_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 81)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_81 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_81_mul13_pow
open HamiltonSquares in
#print axioms sqDec_81_mul17
