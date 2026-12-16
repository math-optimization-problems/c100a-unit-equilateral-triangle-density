module

public import C100a.BochnerSound
import C100a.BochnerShard61

@[expose] public section

namespace C100a

private theorem chOk_63_0 : checkBochnerSegs 153879168 155388032 [(153879168, 154145280), (154145280, 154498176), (154498176, 155005440), (155005440, 155388032)] = true := by decide +kernel
private theorem chOk_63_1 : checkBochnerSegs 155388032 156999360 [(155388032, 155808064), (155808064, 156148032), (156148032, 156565056), (156565056, 156999360)] = true := by decide +kernel
private theorem chOk_63_2 : checkBochnerSegs 156999360 158716992 [(156999360, 157434688), (157434688, 157814208), (157814208, 158239168), (158239168, 158716992)] = true := by decide +kernel
private theorem chOk_63_3 : checkBochnerSegs 158716992 159907840 [(158716992, 159046208), (159046208, 159380928), (159380928, 159907840)] = true := by decide +kernel
theorem bochShardOk_63 (ξ : ℝ) (hlo : fixedVal bochBase ((153879168 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((159907840 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((155388032 : Int) * gridStep)
  · exact checkBochnerSegs_sound 153879168 155388032 _ chOk_63_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((156999360 : Int) * gridStep)
    · exact checkBochnerSegs_sound 155388032 156999360 _ chOk_63_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((158716992 : Int) * gridStep)
      · exact checkBochnerSegs_sound 156999360 158716992 _ chOk_63_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 158716992 159907840 _ chOk_63_3 ξ hlo hhi

end C100a
