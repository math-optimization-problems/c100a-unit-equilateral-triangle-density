module

public import C100a.BochnerSound
import C100a.BochnerShard55

@[expose] public section

namespace C100a

private theorem chOk_57_0 : checkBochnerSegs 118473024 119747648 [(118473024, 118894272), (118894272, 119182016), (119182016, 119444928), (119444928, 119747648)] = true := by decide +kernel
private theorem chOk_57_1 : checkBochnerSegs 119747648 121119424 [(119747648, 120113600), (120113600, 120565696), (120565696, 120825600), (120825600, 121119424)] = true := by decide +kernel
private theorem chOk_57_2 : checkBochnerSegs 121119424 122500352 [(121119424, 121438464), (121438464, 121721920), (121721920, 122063168), (122063168, 122500352)] = true := by decide +kernel
private theorem chOk_57_3 : checkBochnerSegs 122500352 123936576 [(122500352, 122848640), (122848640, 123172160), (123172160, 123523136), (123523136, 123936576)] = true := by decide +kernel
theorem bochShardOk_57 (ξ : ℝ) (hlo : fixedVal bochBase ((118473024 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((123936576 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((119747648 : Int) * gridStep)
  · exact checkBochnerSegs_sound 118473024 119747648 _ chOk_57_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((121119424 : Int) * gridStep)
    · exact checkBochnerSegs_sound 119747648 121119424 _ chOk_57_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((122500352 : Int) * gridStep)
      · exact checkBochnerSegs_sound 121119424 122500352 _ chOk_57_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 122500352 123936576 _ chOk_57_3 ξ hlo hhi

end C100a
