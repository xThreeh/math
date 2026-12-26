import BanLinial.Patterns

/-! Arcs of 24 vertices, threshold 9. -/

namespace BanLinial

theorem checked24_9 : Checked 24 9 T24 300 := by unfold Checked; decide +kernel

end BanLinial
