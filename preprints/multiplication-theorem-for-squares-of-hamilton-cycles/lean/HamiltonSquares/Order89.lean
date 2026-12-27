import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles89

namespace HamiltonSquares

open K89

theorem sqDec_89 : SqDec 89 :=
  sqDec_of_tables (k := 22) (by norm_num) (by norm_num) cyc pos hamilton K89.full

theorem sqDec_89_mul13_pow (r : ℕ) : SqDec (13 ^ r * 89) := sqDec_mul13_pow (by norm_num) sqDec_89 r

theorem sqDec_89_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 89)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_89 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_89_mul13_pow
open HamiltonSquares in
#print axioms sqDec_89_mul17
