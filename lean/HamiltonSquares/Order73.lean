import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles73

namespace HamiltonSquares

open K73

theorem sqDec_73 : SqDec 73 :=
  sqDec_of_tables (k := 18) (by norm_num) (by norm_num) cyc pos hamilton K73.full

theorem sqDec_73_mul13_pow (r : ℕ) : SqDec (13 ^ r * 73) := sqDec_mul13_pow (by norm_num) sqDec_73 r

theorem sqDec_73_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 73)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_73 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_73_mul13_pow
open HamiltonSquares in
#print axioms sqDec_73_mul17
