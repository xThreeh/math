import BanLinial.Blow

/-!
# The five patterns

For `m = 8, 12, 16, 20, 24` the arcs have `m` vertices and start `f r` places before a vertex of residue `r`.
-/

namespace BanLinial

def f8 (r : Nat) : Nat := [4, 3, 4, 3, 3, 4, 3, 4].getD r 0
def T8 : List (List Nat) := table 8 8 f8
theorem good8 : Good 8 8 f8 := by unfold Good; decide +kernel
theorem table8 : Table 8 8 f8 T8 := by unfold Table; decide +kernel

def f12 (r : Nat) : Nat := [6, 5, 6, 5, 6, 5, 5, 6, 5, 6, 5, 6].getD r 0
def T12 : List (List Nat) := table 12 12 f12
theorem good12 : Good 12 12 f12 := by unfold Good; decide +kernel
theorem table12 : Table 12 12 f12 T12 := by unfold Table; decide +kernel

def f16 (r : Nat) : Nat := [8, 7, 8, 8, 7, 8, 8, 8, 7, 8, 7, 7, 8, 7, 7, 7].getD r 0
def T16 : List (List Nat) := table 16 16 f16
theorem good16 : Good 16 16 f16 := by unfold Good; decide +kernel
theorem table16 : Table 16 16 f16 T16 := by unfold Table; decide +kernel

def f20 (r : Nat) : Nat := [10, 9, 10, 10, 9, 10, 10, 9, 10, 10, 9, 10, 9, 9, 10, 9, 9, 10, 9, 9].getD r 0
def T20 : List (List Nat) := table 20 20 f20
theorem good20 : Good 20 20 f20 := by unfold Good; decide +kernel
theorem table20 : Table 20 20 f20 T20 := by unfold Table; decide +kernel

def f24 (r : Nat) : Nat := [12, 12, 11, 12, 12, 11, 12, 11, 11, 12, 12, 12, 11, 11, 12, 11, 11, 12, 11, 12, 12, 11, 11, 11].getD r 0
def T24 : List (List Nat) := table 24 24 f24
theorem good24 : Good 24 24 f24 := by unfold Good; decide +kernel
theorem table24 : Table 24 24 f24 T24 := by unfold Table; decide +kernel

theorem checked8_1 : Checked 8 1 T8 150 := by unfold Checked; decide +kernel
theorem checked8_2 : Checked 8 2 T8 150 := by unfold Checked; decide +kernel
theorem checked8_3 : Checked 8 3 T8 150 := by unfold Checked; decide +kernel
theorem checked12_5 : Checked 12 5 T12 150 := by unfold Checked; decide +kernel
theorem checked16_1 : Checked 16 1 T16 150 := by unfold Checked; decide +kernel
theorem checked16_2 : Checked 16 2 T16 150 := by unfold Checked; decide +kernel
theorem checked16_3 : Checked 16 3 T16 150 := by unfold Checked; decide +kernel
theorem checked16_4 : Checked 16 4 T16 150 := by unfold Checked; decide +kernel
theorem checked16_5 : Checked 16 5 T16 150 := by unfold Checked; decide +kernel
theorem checked16_6 : Checked 16 6 T16 150 := by unfold Checked; decide +kernel
theorem checked16_7 : Checked 16 7 T16 150 := by unfold Checked; decide +kernel
theorem checked20_9 : Checked 20 9 T20 150 := by unfold Checked; decide +kernel

end BanLinial
