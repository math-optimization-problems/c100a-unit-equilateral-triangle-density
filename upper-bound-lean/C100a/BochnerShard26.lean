module

public import C100a.BochnerSound
import C100a.BochnerShard24

@[expose] public section

namespace C100a

private theorem chOk_26_0 : checkBochnerSegs 15847616 15947520 [(15847616, 15881280), (15881280, 15908224), (15908224, 15929920), (15929920, 15947520)] = true := by decide +kernel
private theorem chOk_26_1 : checkBochnerSegs 15947520 15992320 [(15947520, 15961920), (15961920, 15973824), (15973824, 15983808), (15983808, 15992320)] = true := by decide +kernel
private theorem chOk_26_2 : checkBochnerSegs 15992320 16019008 [(15992320, 15999744), (15999744, 16006464), (16006464, 16012800), (16012800, 16019008)] = true := by decide +kernel
private theorem chOk_26_3 : checkBochnerSegs 16019008 16046144 [(16019008, 16025216), (16025216, 16031616), (16031616, 16038464), (16038464, 16046144)] = true := by decide +kernel
theorem bochShardOk_26 (ξ : ℝ) (hlo : fixedVal bochBase ((15847616 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((16046144 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((15947520 : Int) * gridStep)
  · exact checkBochnerSegs_sound 15847616 15947520 _ chOk_26_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((15992320 : Int) * gridStep)
    · exact checkBochnerSegs_sound 15947520 15992320 _ chOk_26_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((16019008 : Int) * gridStep)
      · exact checkBochnerSegs_sound 15992320 16019008 _ chOk_26_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 16019008 16046144 _ chOk_26_3 ξ hlo hhi

end C100a
