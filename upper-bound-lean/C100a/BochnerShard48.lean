module

public import C100a.BochnerSound
import C100a.BochnerShard46

@[expose] public section

namespace C100a

private theorem chOk_48_0 : checkBochnerSegs 74493760 75508352 [(74493760, 74742336), (74742336, 74980736), (74980736, 75230720), (75230720, 75508352)] = true := by decide +kernel
private theorem chOk_48_1 : checkBochnerSegs 75508352 76671104 [(75508352, 75851584), (75851584, 76123520), (76123520, 76366016), (76366016, 76671104)] = true := by decide +kernel
private theorem chOk_48_2 : checkBochnerSegs 76671104 77873344 [(76671104, 76972160), (76972160, 77169600), (77169600, 77438848), (77438848, 77873344)] = true := by decide +kernel
private theorem chOk_48_3 : checkBochnerSegs 77873344 78761792 [(77873344, 78158592), (78158592, 78360384), (78360384, 78540096), (78540096, 78761792)] = true := by decide +kernel
theorem bochShardOk_48 (ξ : ℝ) (hlo : fixedVal bochBase ((74493760 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((78761792 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((75508352 : Int) * gridStep)
  · exact checkBochnerSegs_sound 74493760 75508352 _ chOk_48_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((76671104 : Int) * gridStep)
    · exact checkBochnerSegs_sound 75508352 76671104 _ chOk_48_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((77873344 : Int) * gridStep)
      · exact checkBochnerSegs_sound 76671104 77873344 _ chOk_48_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 77873344 78761792 _ chOk_48_3 ξ hlo hhi

end C100a
