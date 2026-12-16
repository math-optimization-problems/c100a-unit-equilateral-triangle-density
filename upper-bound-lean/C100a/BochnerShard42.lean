module

public import C100a.BochnerSound
import C100a.BochnerShard40

@[expose] public section

namespace C100a

private theorem chOk_42_0 : checkBochnerSegs 51554944 52210752 [(51554944, 51719424), (51719424, 51863232), (51863232, 52035264), (52035264, 52210752)] = true := by decide +kernel
private theorem chOk_42_1 : checkBochnerSegs 52210752 53211136 [(52210752, 52389056), (52389056, 52659968), (52659968, 53002688), (53002688, 53211136)] = true := by decide +kernel
private theorem chOk_42_2 : checkBochnerSegs 53211136 53934656 [(53211136, 53331072), (53331072, 53443968), (53443968, 53628672), (53628672, 53934656)] = true := by decide +kernel
private theorem chOk_42_3 : checkBochnerSegs 53934656 54996352 [(53934656, 54150144), (54150144, 54331840), (54331840, 54638336), (54638336, 54996352)] = true := by decide +kernel
theorem bochShardOk_42 (ξ : ℝ) (hlo : fixedVal bochBase ((51554944 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((54996352 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((52210752 : Int) * gridStep)
  · exact checkBochnerSegs_sound 51554944 52210752 _ chOk_42_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((53211136 : Int) * gridStep)
    · exact checkBochnerSegs_sound 52210752 53211136 _ chOk_42_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((53934656 : Int) * gridStep)
      · exact checkBochnerSegs_sound 53211136 53934656 _ chOk_42_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 53934656 54996352 _ chOk_42_3 ξ hlo hhi

end C100a
