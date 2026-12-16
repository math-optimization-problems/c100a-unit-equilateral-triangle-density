module

public import C100a.BochnerSound
import C100a.BochnerShard35

@[expose] public section

namespace C100a

private theorem chOk_37_0 : checkBochnerSegs 36826880 37523904 [(36826880, 37064960), (37064960, 37246144), (37246144, 37386240), (37386240, 37523904)] = true := by decide +kernel
private theorem chOk_37_1 : checkBochnerSegs 37523904 38325760 [(37523904, 37708224), (37708224, 37960384), (37960384, 38169408), (38169408, 38325760)] = true := by decide +kernel
private theorem chOk_37_2 : checkBochnerSegs 38325760 38890112 [(38325760, 38473920), (38473920, 38624832), (38624832, 38766720), (38766720, 38890112)] = true := by decide +kernel
private theorem chOk_37_3 : checkBochnerSegs 38890112 39323328 [(38890112, 38995520), (38995520, 39090880), (39090880, 39190464), (39190464, 39323328)] = true := by decide +kernel
theorem bochShardOk_37 (ξ : ℝ) (hlo : fixedVal bochBase ((36826880 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((39323328 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((37523904 : Int) * gridStep)
  · exact checkBochnerSegs_sound 36826880 37523904 _ chOk_37_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((38325760 : Int) * gridStep)
    · exact checkBochnerSegs_sound 37523904 38325760 _ chOk_37_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((38890112 : Int) * gridStep)
      · exact checkBochnerSegs_sound 38325760 38890112 _ chOk_37_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 38890112 39323328 _ chOk_37_3 ξ hlo hhi

end C100a
