module

public import C100a.BochnerSound
import C100a.BochnerShard63

@[expose] public section

namespace C100a

private theorem chOk_19_0 : checkBochnerSegs 9901056 10485888 [(9901056, 10046784), (10046784, 10221952), (10221952, 10364288), (10364288, 10485888)] = true := by decide +kernel
private theorem chOk_19_1 : checkBochnerSegs 10485888 10811648 [(10485888, 10592960), (10592960, 10683840), (10683840, 10756416), (10756416, 10811648)] = true := by decide +kernel
private theorem chOk_19_2 : checkBochnerSegs 10811648 10919296 [(10811648, 10852544), (10852544, 10882368), (10882368, 10903872), (10903872, 10919296)] = true := by decide +kernel
private theorem chOk_19_3 : checkBochnerSegs 10919296 10947456 [(10919296, 10930304), (10930304, 10938112), (10938112, 10943616), (10943616, 10947456)] = true := by decide +kernel
theorem bochShardOk_19 (ξ : ℝ) (hlo : fixedVal bochBase ((9901056 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((10947456 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((10485888 : Int) * gridStep)
  · exact checkBochnerSegs_sound 9901056 10485888 _ chOk_19_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((10811648 : Int) * gridStep)
    · exact checkBochnerSegs_sound 10485888 10811648 _ chOk_19_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((10919296 : Int) * gridStep)
      · exact checkBochnerSegs_sound 10811648 10919296 _ chOk_19_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 10919296 10947456 _ chOk_19_3 ξ hlo hhi

end C100a
