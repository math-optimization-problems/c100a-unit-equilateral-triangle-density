module

public import C100a.BochnerSound
import C100a.BochnerShard28

@[expose] public section

namespace C100a

private theorem chOk_30_0 : checkBochnerSegs 20484736 20995008 [(20484736, 20653056), (20653056, 20807680), (20807680, 20919104), (20919104, 20995008)] = true := by decide +kernel
private theorem chOk_30_1 : checkBochnerSegs 20995008 21287680 [(20995008, 21062784), (21062784, 21130944), (21130944, 21199296), (21199296, 21287680)] = true := by decide +kernel
private theorem chOk_30_2 : checkBochnerSegs 21287680 21989248 [(21287680, 21438912), (21438912, 21649984), (21649984, 21832960), (21832960, 21989248)] = true := by decide +kernel
private theorem chOk_30_3 : checkBochnerSegs 21989248 22497792 [(21989248, 22147008), (22147008, 22292224), (22292224, 22406592), (22406592, 22497792)] = true := by decide +kernel
theorem bochShardOk_30 (ξ : ℝ) (hlo : fixedVal bochBase ((20484736 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((22497792 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((20995008 : Int) * gridStep)
  · exact checkBochnerSegs_sound 20484736 20995008 _ chOk_30_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((21287680 : Int) * gridStep)
    · exact checkBochnerSegs_sound 20995008 21287680 _ chOk_30_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((21989248 : Int) * gridStep)
      · exact checkBochnerSegs_sound 21287680 21989248 _ chOk_30_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 21989248 22497792 _ chOk_30_3 ξ hlo hhi

end C100a
