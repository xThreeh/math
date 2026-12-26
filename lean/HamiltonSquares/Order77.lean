import HamiltonSquares.Tables
import HamiltonSquares.Mul17
import HamiltonSquares.Cycles77

namespace HamiltonSquares

open K77

theorem sqDec_77 : SqDec 77 :=
  sqDec_of_tables (k := 19) (by norm_num) (by norm_num) cyc pos hamilton K77.full

theorem sqDec_77_mul13_pow (r : ℕ) : SqDec (13 ^ r * 77) := sqDec_mul13_pow (by norm_num) sqDec_77 r

theorem sqDec_77_mul17 (r : ℕ) : SqDec (17 * (13 ^ r * 77)) :=
  sqDec_mul17_mul13_pow (by norm_num) (by norm_num) sqDec_77 r

end HamiltonSquares

open HamiltonSquares in
#print axioms sqDec_77_mul13_pow
open HamiltonSquares in
#print axioms sqDec_77_mul17
