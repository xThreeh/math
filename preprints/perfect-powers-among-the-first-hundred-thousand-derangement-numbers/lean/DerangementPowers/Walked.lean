import DerangementPowers.Block00
import DerangementPowers.Block01
import DerangementPowers.Block02
import DerangementPowers.Block03
import DerangementPowers.Block04
import DerangementPowers.Block05
import DerangementPowers.Block06
import DerangementPowers.Block07
import DerangementPowers.Block08
import DerangementPowers.Block09
import DerangementPowers.Block10
import DerangementPowers.Block11
import DerangementPowers.Block12
import DerangementPowers.Block13
import DerangementPowers.Block14
import DerangementPowers.Block15
import DerangementPowers.Block16
import DerangementPowers.Block17
import DerangementPowers.Block18
import DerangementPowers.Block19

/-! The walk up to `n = 100000`, put together. -/

namespace DerangementPowers

theorem walked {n : ℕ} (h5 : 5 ≤ n) (hn : n ≤ 100000) : NotPower (numDerangements n) := by
  have ha : a00 = numDerangements 3 % bigM := by decide +kernel
  have hb : b00 = numDerangements (3 + 1) % bigM := by decide +kernel
  obtain ⟨h00, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 5003 block00 rfl ha hb
  obtain ⟨h01, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 10003 block01 rfl ha hb
  obtain ⟨h02, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 15003 block02 rfl ha hb
  obtain ⟨h03, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 20003 block03 rfl ha hb
  obtain ⟨h04, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 25003 block04 rfl ha hb
  obtain ⟨h05, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 30003 block05 rfl ha hb
  obtain ⟨h06, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 35003 block06 rfl ha hb
  obtain ⟨h07, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 40003 block07 rfl ha hb
  obtain ⟨h08, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 45003 block08 rfl ha hb
  obtain ⟨h09, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 50003 block09 rfl ha hb
  obtain ⟨h10, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 55003 block10 rfl ha hb
  obtain ⟨h11, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 60003 block11 rfl ha hb
  obtain ⟨h12, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 65003 block12 rfl ha hb
  obtain ⟨h13, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 70003 block13 rfl ha hb
  obtain ⟨h14, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 75003 block14 rfl ha hb
  obtain ⟨h15, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 80003 block15 rfl ha hb
  obtain ⟨h16, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 85003 block16 rfl ha hb
  obtain ⟨h17, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 90003 block17 rfl ha hb
  obtain ⟨h18, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 95003 block18 rfl ha hb
  obtain ⟨h19, ha, hb⟩ := walk_sound bigM _ _ _ _ _ _ _ _ 99999 block19 rfl ha hb
  rcases Nat.lt_or_ge 5004 n with hn00 | hn00
  swap
  · exact h00 n (by omega) (by omega)
  rcases Nat.lt_or_ge 10004 n with hn01 | hn01
  swap
  · exact h01 n (by omega) (by omega)
  rcases Nat.lt_or_ge 15004 n with hn02 | hn02
  swap
  · exact h02 n (by omega) (by omega)
  rcases Nat.lt_or_ge 20004 n with hn03 | hn03
  swap
  · exact h03 n (by omega) (by omega)
  rcases Nat.lt_or_ge 25004 n with hn04 | hn04
  swap
  · exact h04 n (by omega) (by omega)
  rcases Nat.lt_or_ge 30004 n with hn05 | hn05
  swap
  · exact h05 n (by omega) (by omega)
  rcases Nat.lt_or_ge 35004 n with hn06 | hn06
  swap
  · exact h06 n (by omega) (by omega)
  rcases Nat.lt_or_ge 40004 n with hn07 | hn07
  swap
  · exact h07 n (by omega) (by omega)
  rcases Nat.lt_or_ge 45004 n with hn08 | hn08
  swap
  · exact h08 n (by omega) (by omega)
  rcases Nat.lt_or_ge 50004 n with hn09 | hn09
  swap
  · exact h09 n (by omega) (by omega)
  rcases Nat.lt_or_ge 55004 n with hn10 | hn10
  swap
  · exact h10 n (by omega) (by omega)
  rcases Nat.lt_or_ge 60004 n with hn11 | hn11
  swap
  · exact h11 n (by omega) (by omega)
  rcases Nat.lt_or_ge 65004 n with hn12 | hn12
  swap
  · exact h12 n (by omega) (by omega)
  rcases Nat.lt_or_ge 70004 n with hn13 | hn13
  swap
  · exact h13 n (by omega) (by omega)
  rcases Nat.lt_or_ge 75004 n with hn14 | hn14
  swap
  · exact h14 n (by omega) (by omega)
  rcases Nat.lt_or_ge 80004 n with hn15 | hn15
  swap
  · exact h15 n (by omega) (by omega)
  rcases Nat.lt_or_ge 85004 n with hn16 | hn16
  swap
  · exact h16 n (by omega) (by omega)
  rcases Nat.lt_or_ge 90004 n with hn17 | hn17
  swap
  · exact h17 n (by omega) (by omega)
  rcases Nat.lt_or_ge 95004 n with hn18 | hn18
  swap
  · exact h18 n (by omega) (by omega)
  exact h19 n (by omega) (by omega)

end DerangementPowers
