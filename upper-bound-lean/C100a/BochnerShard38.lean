module

public import C100a.BochnerSound
import C100a.BochnerShard36

@[expose] public section

namespace C100a

private theorem chOk_38_0 : checkBochnerSegs 39323328 40149696 [(39323328, 39556736), (39556736, 39837312), (39837312, 40008512), (40008512, 40149696)] = true := by decide +kernel
private theorem chOk_38_1 : checkBochnerSegs 40149696 40836672 [(40149696, 40330176), (40330176, 40539648), (40539648, 40703424), (40703424, 40836672)] = true := by decide +kernel
private theorem chOk_38_2 : checkBochnerSegs 40836672 41617920 [(40836672, 40981120), (40981120, 41175488), (41175488, 41415680), (41415680, 41617920)] = true := by decide +kernel
private theorem chOk_38_3 : checkBochnerSegs 41617920 42216256 [(41617920, 41762048), (41762048, 41888768), (41888768, 42034816), (42034816, 42216256)] = true := by decide +kernel
theorem bochShardOk_38 (ξ : ℝ) (hlo : fixedVal bochBase ((39323328 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((42216256 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((40149696 : Int) * gridStep)
  · exact checkBochnerSegs_sound 39323328 40149696 _ chOk_38_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((40836672 : Int) * gridStep)
    · exact checkBochnerSegs_sound 40149696 40836672 _ chOk_38_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((41617920 : Int) * gridStep)
      · exact checkBochnerSegs_sound 40836672 41617920 _ chOk_38_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 41617920 42216256 _ chOk_38_3 ξ hlo hhi

end C100a
