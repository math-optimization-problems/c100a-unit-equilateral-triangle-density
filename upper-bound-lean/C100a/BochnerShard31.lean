module

public import C100a.BochnerSound
import C100a.BochnerShard29

@[expose] public section

namespace C100a

private theorem chOk_31_0 : checkBochnerSegs 22497792 22847296 [(22497792, 22581824), (22581824, 22666048), (22666048, 22751552), (22751552, 22847296)] = true := by decide +kernel
private theorem chOk_31_1 : checkBochnerSegs 22847296 23603008 [(22847296, 22963968), (22963968, 23133248), (23133248, 23388480), (23388480, 23603008)] = true := by decide +kernel
private theorem chOk_31_2 : checkBochnerSegs 23603008 24039360 [(23603008, 23738944), (23738944, 23846080), (23846080, 23944896), (23944896, 24039360)] = true := by decide +kernel
private theorem chOk_31_3 : checkBochnerSegs 24039360 24394752 [(24039360, 24128128), (24128128, 24212928), (24212928, 24298176), (24298176, 24394752)] = true := by decide +kernel
theorem bochShardOk_31 (ξ : ℝ) (hlo : fixedVal bochBase ((22497792 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((24394752 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((22847296 : Int) * gridStep)
  · exact checkBochnerSegs_sound 22497792 22847296 _ chOk_31_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((23603008 : Int) * gridStep)
    · exact checkBochnerSegs_sound 22847296 23603008 _ chOk_31_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((24039360 : Int) * gridStep)
      · exact checkBochnerSegs_sound 23603008 24039360 _ chOk_31_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 24039360 24394752 _ chOk_31_3 ξ hlo hhi

end C100a
