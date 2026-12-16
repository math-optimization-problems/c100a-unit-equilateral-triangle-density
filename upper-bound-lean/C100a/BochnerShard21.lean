module

public import C100a.BochnerSound
import C100a.BochnerShard18

@[expose] public section

namespace C100a

private theorem chOk_21_0 : checkBochnerSegs 10958016 10959424 [(10958016, 10958720), (10958720, 10959424)] = true := by decide +kernel
private theorem chOk_21_1 : checkBochnerSegs 10959424 10961024 [(10959424, 10960128), (10960128, 10961024)] = true := by decide +kernel
private theorem chOk_21_2 : checkBochnerSegs 10961024 10963712 [(10961024, 10962176), (10962176, 10963712)] = true := by decide +kernel
private theorem chOk_21_3 : checkBochnerSegs 10963712 10969088 [(10963712, 10964224), (10964224, 10965184), (10965184, 10966720), (10966720, 10969088)] = true := by decide +kernel
theorem bochShardOk_21 (ξ : ℝ) (hlo : fixedVal bochBase ((10958016 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((10969088 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((10959424 : Int) * gridStep)
  · exact checkBochnerSegs_sound 10958016 10959424 _ chOk_21_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((10961024 : Int) * gridStep)
    · exact checkBochnerSegs_sound 10959424 10961024 _ chOk_21_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((10963712 : Int) * gridStep)
      · exact checkBochnerSegs_sound 10961024 10963712 _ chOk_21_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 10963712 10969088 _ chOk_21_3 ξ hlo hhi

end C100a
