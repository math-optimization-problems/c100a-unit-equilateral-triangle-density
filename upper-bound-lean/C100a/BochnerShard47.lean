module

public import C100a.BochnerSound
import C100a.BochnerShard45

@[expose] public section

namespace C100a

private theorem chOk_47_0 : checkBochnerSegs 70358848 71397568 [(70358848, 70529024), (70529024, 70782336), (70782336, 71129600), (71129600, 71397568)] = true := by decide +kernel
private theorem chOk_47_1 : checkBochnerSegs 71397568 72456256 [(71397568, 71672384), (71672384, 71951360), (71951360, 72200640), (72200640, 72456256)] = true := by decide +kernel
private theorem chOk_47_2 : checkBochnerSegs 72456256 73470656 [(72456256, 72825664), (72825664, 73146688), (73146688, 73332992), (73332992, 73470656)] = true := by decide +kernel
private theorem chOk_47_3 : checkBochnerSegs 73470656 74493760 [(73470656, 73613696), (73613696, 73811008), (73811008, 74133120), (74133120, 74493760)] = true := by decide +kernel
theorem bochShardOk_47 (ξ : ℝ) (hlo : fixedVal bochBase ((70358848 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((74493760 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((71397568 : Int) * gridStep)
  · exact checkBochnerSegs_sound 70358848 71397568 _ chOk_47_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((72456256 : Int) * gridStep)
    · exact checkBochnerSegs_sound 71397568 72456256 _ chOk_47_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((73470656 : Int) * gridStep)
      · exact checkBochnerSegs_sound 72456256 73470656 _ chOk_47_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 73470656 74493760 _ chOk_47_3 ξ hlo hhi

end C100a
