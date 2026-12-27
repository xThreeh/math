import BanLinial.Rounds

/-! Arcs of 24 vertices, threshold 10. -/

namespace BanLinial

set_option maxRecDepth 100000 in
theorem ends24_10 : ends 24 ((many 10 24).getD 10 0) (rest 24) (rounds24 12) (mask.full 24) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem holds24_10 : holds 24 ((many 10 24).getD 10 0) (mask.full 24)
    (tour 24 ((many 10 24).getD 10 0) (mask.full 24) round24 0) round24
    (tour 24 ((many 10 24).getD 10 0) (mask.full 24) round24 0) = true := by decide +kernel

end BanLinial
