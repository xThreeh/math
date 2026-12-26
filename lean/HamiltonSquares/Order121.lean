import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles121

namespace HamiltonSquares

open K121

theorem sqDec_121 : SqDec 121 :=
  sqDec_of_tables (k := 30) (by norm_num) (by norm_num) cyc pos hamilton K121.full

theorem sqDec_121_mul13_pow (r : ℕ) : SqDec (13 ^ r * 121) := sqDec_mul13_pow (by norm_num) sqDec_121 r

theorem sqDec_121_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 121)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_121 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_121_mul13_pow
open HamiltonSquares in
#print axioms sqDec_121_mul17
