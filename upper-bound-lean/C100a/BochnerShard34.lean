module

public import C100a.BochnerSound
import C100a.BochnerShard32

@[expose] public section

namespace C100a

private theorem chOk_34_0 : checkBochnerSegs 28958272 29471616 [(28958272, 29093504), (29093504, 29205888), (29205888, 29317696), (29317696, 29471616)] = true := by decide +kernel
private theorem chOk_34_1 : checkBochnerSegs 29471616 30313216 [(29471616, 29726080), (29726080, 30000576), (30000576, 30188800), (30188800, 30313216)] = true := by decide +kernel
private theorem chOk_34_2 : checkBochnerSegs 30313216 30837696 [(30313216, 30417984), (30417984, 30531584), (30531584, 30673024), (30673024, 30837696)] = true := by decide +kernel
private theorem chOk_34_3 : checkBochnerSegs 30837696 31583104 [(30837696, 31008000), (31008000, 31190400), (31190400, 31388544), (31388544, 31583104)] = true := by decide +kernel
theorem bochShardOk_34 (ξ : ℝ) (hlo : fixedVal bochBase ((28958272 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((31583104 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((29471616 : Int) * gridStep)
  · exact checkBochnerSegs_sound 28958272 29471616 _ chOk_34_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((30313216 : Int) * gridStep)
    · exact checkBochnerSegs_sound 29471616 30313216 _ chOk_34_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((30837696 : Int) * gridStep)
      · exact checkBochnerSegs_sound 30313216 30837696 _ chOk_34_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 30837696 31583104 _ chOk_34_3 ξ hlo hhi

end C100a
