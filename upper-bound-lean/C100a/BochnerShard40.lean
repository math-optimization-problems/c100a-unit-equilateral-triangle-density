module

public import C100a.BochnerSound
import C100a.BochnerShard38

@[expose] public section

namespace C100a

private theorem chOk_40_0 : checkBochnerSegs 45243392 45785856 [(45243392, 45419456), (45419456, 45560448), (45560448, 45671616), (45671616, 45785856)] = true := by decide +kernel
private theorem chOk_40_1 : checkBochnerSegs 45785856 46744960 [(45785856, 45962496), (45962496, 46298048), (46298048, 46587776), (46587776, 46744960)] = true := by decide +kernel
private theorem chOk_40_2 : checkBochnerSegs 46744960 47423040 [(46744960, 46877696), (46877696, 47052416), (47052416, 47264640), (47264640, 47423040)] = true := by decide +kernel
private theorem chOk_40_3 : checkBochnerSegs 47423040 48236160 [(47423040, 47553152), (47553152, 47723776), (47723776, 47985984), (47985984, 48236160)] = true := by decide +kernel
theorem bochShardOk_40 (ξ : ℝ) (hlo : fixedVal bochBase ((45243392 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((48236160 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((45785856 : Int) * gridStep)
  · exact checkBochnerSegs_sound 45243392 45785856 _ chOk_40_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((46744960 : Int) * gridStep)
    · exact checkBochnerSegs_sound 45785856 46744960 _ chOk_40_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((47423040 : Int) * gridStep)
      · exact checkBochnerSegs_sound 46744960 47423040 _ chOk_40_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 47423040 48236160 _ chOk_40_3 ξ hlo hhi

end C100a
