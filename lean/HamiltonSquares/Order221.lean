import HamiltonSquares.Tables
import HamiltonSquares.Cycles221

namespace HamiltonSquares

open K221

theorem sqDec_221 : SqDec 221 :=
  sqDec_of_tables (k := 55) (by norm_num) (by norm_num) cyc pos hamilton K221.full

theorem sqDec_221_mul13_pow (r : ℕ) : SqDec (13 ^ r * 221) := sqDec_mul13_pow (by norm_num) sqDec_221 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_221_mul13_pow
