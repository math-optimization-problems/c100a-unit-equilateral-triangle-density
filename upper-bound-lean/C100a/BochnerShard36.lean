module

public import C100a.BochnerSound
import C100a.BochnerShard34

@[expose] public section

namespace C100a

private theorem chOk_36_0 : checkBochnerSegs 34072512 34918528 [(34072512, 34180544), (34180544, 34352064), (34352064, 34612736), (34612736, 34918528)] = true := by decide +kernel
private theorem chOk_36_1 : checkBochnerSegs 34918528 35396544 [(34918528, 35117248), (35117248, 35221056), (35221056, 35302720), (35302720, 35396544)] = true := by decide +kernel
private theorem chOk_36_2 : checkBochnerSegs 35396544 36014464 [(35396544, 35533376), (35533376, 35707904), (35707904, 35866816), (35866816, 36014464)] = true := by decide +kernel
private theorem chOk_36_3 : checkBochnerSegs 36014464 36826880 [(36014464, 36181824), (36181824, 36374144), (36374144, 36584640), (36584640, 36826880)] = true := by decide +kernel
theorem bochShardOk_36 (ξ : ℝ) (hlo : fixedVal bochBase ((34072512 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((36826880 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((34918528 : Int) * gridStep)
  · exact checkBochnerSegs_sound 34072512 34918528 _ chOk_36_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((35396544 : Int) * gridStep)
    · exact checkBochnerSegs_sound 34918528 35396544 _ chOk_36_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((36014464 : Int) * gridStep)
      · exact checkBochnerSegs_sound 35396544 36014464 _ chOk_36_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 36014464 36826880 _ chOk_36_3 ξ hlo hhi

end C100a
