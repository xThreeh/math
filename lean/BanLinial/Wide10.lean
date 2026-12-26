import BanLinial.Patterns

/-! Arcs of 24 vertices, threshold 10. -/

namespace BanLinial

theorem checked24_10 : Checked 24 10 T24 300 := by unfold Checked; decide +kernel

end BanLinial
