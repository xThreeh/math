import BanLinial.Rounds

/-! Arcs of 24 vertices, threshold 9. -/

namespace BanLinial

set_option maxRecDepth 100000 in
theorem ends24_9 : ends 24 ((many 9 24).getD 9 0) (rest 24) (rounds24 12) (mask.full 24) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem holds24_9 : holds 24 ((many 9 24).getD 9 0) (mask.full 24)
    (tour 24 ((many 9 24).getD 9 0) (mask.full 24) round24 0) round24
    (tour 24 ((many 9 24).getD 9 0) (mask.full 24) round24 0) = true := by decide +kernel

end BanLinial
