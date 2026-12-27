import HamiltonSquares.Tables
import HamiltonSquares.Cycles153

namespace HamiltonSquares

open K153

theorem sqDec_153 : SqDec 153 :=
  sqDec_of_tables (k := 38) (by norm_num) (by norm_num) cyc pos hamilton K153.full

theorem sqDec_153_mul13_pow (r : ℕ) : SqDec (13 ^ r * 153) := sqDec_mul13_pow (by norm_num) sqDec_153 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_153_mul13_pow
