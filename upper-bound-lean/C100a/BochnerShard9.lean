module

public import C100a.BochnerSound
import C100a.BochnerShard7

@[expose] public section

namespace C100a

private theorem chOk_9_0 : checkBochnerSegs 3445696 4070272 [(3445696, 3622848), (3622848, 3780800), (3780800, 3934464), (3934464, 4070272)] = true := by decide +kernel
private theorem chOk_9_1 : checkBochnerSegs 4070272 4378944 [(4070272, 4177792), (4177792, 4260864), (4260864, 4326144), (4326144, 4378944)] = true := by decide +kernel
private theorem chOk_9_2 : checkBochnerSegs 4378944 4518592 [(4378944, 4422784), (4422784, 4459904), (4459904, 4491584), (4491584, 4518592)] = true := by decide +kernel
private theorem chOk_9_3 : checkBochnerSegs 4518592 4590464 [(4518592, 4541568), (4541568, 4560896), (4560896, 4577088), (4577088, 4590464)] = true := by decide +kernel
private theorem chOk_9_4 : checkBochnerSegs 4590464 4623872 [(4590464, 4601472), (4601472, 4610496), (4610496, 4617856), (4617856, 4623872)] = true := by decide +kernel
theorem bochShardOk_9 (ξ : ℝ) (hlo : fixedVal bochBase ((3445696 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((4623872 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((4070272 : Int) * gridStep)
  · exact checkBochnerSegs_sound 3445696 4070272 _ chOk_9_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((4378944 : Int) * gridStep)
    · exact checkBochnerSegs_sound 4070272 4378944 _ chOk_9_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((4518592 : Int) * gridStep)
      · exact checkBochnerSegs_sound 4378944 4518592 _ chOk_9_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((4590464 : Int) * gridStep)
        · exact checkBochnerSegs_sound 4518592 4590464 _ chOk_9_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 4590464 4623872 _ chOk_9_4 ξ hlo hhi

end C100a
