module

public import C100a.BochnerSound
import C100a.BochnerShard47

@[expose] public section

namespace C100a

private theorem chOk_49_0 : checkBochnerSegs 78761792 79992384 [(78761792, 79051520), (79051520, 79420544), (79420544, 79719104), (79719104, 79992384)] = true := by decide +kernel
private theorem chOk_49_1 : checkBochnerSegs 79992384 81227264 [(79992384, 80290560), (80290560, 80656128), (80656128, 80955136), (80955136, 81227264)] = true := by decide +kernel
private theorem chOk_49_2 : checkBochnerSegs 81227264 82287040 [(81227264, 81489920), (81489920, 81772416), (81772416, 82005248), (82005248, 82287040)] = true := by decide +kernel
private theorem chOk_49_3 : checkBochnerSegs 82287040 83591936 [(82287040, 82654656), (82654656, 82963712), (82963712, 83309568), (83309568, 83591936)] = true := by decide +kernel
theorem bochShardOk_49 (ξ : ℝ) (hlo : fixedVal bochBase ((78761792 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((83591936 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((79992384 : Int) * gridStep)
  · exact checkBochnerSegs_sound 78761792 79992384 _ chOk_49_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((81227264 : Int) * gridStep)
    · exact checkBochnerSegs_sound 79992384 81227264 _ chOk_49_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((82287040 : Int) * gridStep)
      · exact checkBochnerSegs_sound 81227264 82287040 _ chOk_49_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 82287040 83591936 _ chOk_49_3 ξ hlo hhi

end C100a
