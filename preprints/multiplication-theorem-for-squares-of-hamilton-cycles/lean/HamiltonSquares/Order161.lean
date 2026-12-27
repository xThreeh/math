import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles161

namespace HamiltonSquares

open K161

theorem sqDec_161 : SqDec 161 :=
  sqDec_of_tables (k := 40) (by norm_num) (by norm_num) cyc pos hamilton K161.full

theorem sqDec_161_mul13_pow (r : ℕ) : SqDec (13 ^ r * 161) := sqDec_mul13_pow (by norm_num) sqDec_161 r

theorem sqDec_161_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 161)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_161 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_161_mul13_pow
open HamiltonSquares in
#print axioms sqDec_161_mul17
