module

public import C100a.BochnerSound
import C100a.BochnerShard27

@[expose] public section

namespace C100a

private theorem chOk_29_0 : checkBochnerSegs 18694848 18985472 [(18694848, 18771200), (18771200, 18842304), (18842304, 18913728), (18913728, 18985472)] = true := by decide +kernel
private theorem chOk_29_1 : checkBochnerSegs 18985472 19350592 [(18985472, 19062912), (19062912, 19149056), (19149056, 19245632), (19245632, 19350592)] = true := by decide +kernel
private theorem chOk_29_2 : checkBochnerSegs 19350592 19970752 [(19350592, 19465856), (19465856, 19607552), (19607552, 19790656), (19790656, 19970752)] = true := by decide +kernel
private theorem chOk_29_3 : checkBochnerSegs 19970752 20484736 [(19970752, 20106944), (20106944, 20220928), (20220928, 20340160), (20340160, 20484736)] = true := by decide +kernel
theorem bochShardOk_29 (ξ : ℝ) (hlo : fixedVal bochBase ((18694848 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((20484736 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((18985472 : Int) * gridStep)
  · exact checkBochnerSegs_sound 18694848 18985472 _ chOk_29_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((19350592 : Int) * gridStep)
    · exact checkBochnerSegs_sound 18985472 19350592 _ chOk_29_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((19970752 : Int) * gridStep)
      · exact checkBochnerSegs_sound 19350592 19970752 _ chOk_29_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 19970752 20484736 _ chOk_29_3 ξ hlo hhi

end C100a
