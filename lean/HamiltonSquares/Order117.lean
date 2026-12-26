import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles117

namespace HamiltonSquares

open K117

theorem sqDec_117 : SqDec 117 :=
  sqDec_of_tables (k := 29) (by norm_num) (by norm_num) cyc pos hamilton K117.full

theorem sqDec_117_mul13_pow (r : ℕ) : SqDec (13 ^ r * 117) := sqDec_mul13_pow (by norm_num) sqDec_117 r

theorem sqDec_117_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 117)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_117 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_117_mul13_pow
open HamiltonSquares in
#print axioms sqDec_117_mul17
