import BanLinial.Patterns

/-! Arcs of 24 vertices, threshold 11. -/

namespace BanLinial

theorem checked24_11 : Checked 24 11 T24 300 := by unfold Checked; decide +kernel

end BanLinial
