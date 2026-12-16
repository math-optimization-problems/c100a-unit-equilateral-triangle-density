module

public import C100a.BochnerSound
import C100a.BochnerShard54

@[expose] public section

namespace C100a

private theorem chOk_56_0 : checkBochnerSegs 113133376 114433920 [(113133376, 113378624), (113378624, 113811328), (113811328, 114209856), (114209856, 114433920)] = true := by decide +kernel
private theorem chOk_56_1 : checkBochnerSegs 114433920 115906496 [(114433920, 114748928), (114748928, 115141440), (115141440, 115556480), (115556480, 115906496)] = true := by decide +kernel
private theorem chOk_56_2 : checkBochnerSegs 115906496 117213120 [(115906496, 116203264), (116203264, 116556352), (116556352, 116862464), (116862464, 117213120)] = true := by decide +kernel
private theorem chOk_56_3 : checkBochnerSegs 117213120 118473024 [(117213120, 117675008), (117675008, 117995520), (117995520, 118214976), (118214976, 118473024)] = true := by decide +kernel
theorem bochShardOk_56 (ξ : ℝ) (hlo : fixedVal bochBase ((113133376 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((118473024 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((114433920 : Int) * gridStep)
  · exact checkBochnerSegs_sound 113133376 114433920 _ chOk_56_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((115906496 : Int) * gridStep)
    · exact checkBochnerSegs_sound 114433920 115906496 _ chOk_56_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((117213120 : Int) * gridStep)
      · exact checkBochnerSegs_sound 115906496 117213120 _ chOk_56_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 117213120 118473024 _ chOk_56_3 ξ hlo hhi

end C100a
