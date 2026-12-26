import HamiltonSquares.Tables
import HamiltonSquares.Cycles85

namespace HamiltonSquares

open K85

theorem sqDec_85 : SqDec 85 :=
  sqDec_of_tables (k := 21) (by norm_num) (by norm_num) cyc pos hamilton K85.full

theorem sqDec_85_mul13_pow (r : ℕ) : SqDec (13 ^ r * 85) := sqDec_mul13_pow (by norm_num) sqDec_85 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_85_mul13_pow
