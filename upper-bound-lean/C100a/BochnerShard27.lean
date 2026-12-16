module

public import C100a.BochnerSound
import C100a.BochnerShard25

@[expose] public section

namespace C100a

private theorem chOk_27_0 : checkBochnerSegs 16046144 16091712 [(16046144, 16054912), (16054912, 16065152), (16065152, 16077248), (16077248, 16091712)] = true := by decide +kernel
private theorem chOk_27_1 : checkBochnerSegs 16091712 16187328 [(16091712, 16109120), (16109120, 16130240), (16130240, 16155904), (16155904, 16187328)] = true := by decide +kernel
private theorem chOk_27_2 : checkBochnerSegs 16187328 16414976 [(16187328, 16226112), (16226112, 16274496), (16274496, 16335808), (16335808, 16414976)] = true := by decide +kernel
private theorem chOk_27_3 : checkBochnerSegs 16414976 17008064 [(16414976, 16555968), (16555968, 16765440), (16765440, 16922112), (16922112, 17008064)] = true := by decide +kernel
theorem bochShardOk_27 (ξ : ℝ) (hlo : fixedVal bochBase ((16046144 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((17008064 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((16091712 : Int) * gridStep)
  · exact checkBochnerSegs_sound 16046144 16091712 _ chOk_27_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((16187328 : Int) * gridStep)
    · exact checkBochnerSegs_sound 16091712 16187328 _ chOk_27_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((16414976 : Int) * gridStep)
      · exact checkBochnerSegs_sound 16187328 16414976 _ chOk_27_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 16414976 17008064 _ chOk_27_3 ξ hlo hhi

end C100a
