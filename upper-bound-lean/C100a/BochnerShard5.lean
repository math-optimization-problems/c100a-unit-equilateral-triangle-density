module

public import C100a.BochnerSound
import C100a.SwarLeafSound

@[expose] public section

namespace C100a

private theorem chOk_5_0 : checkBochnerSegs 1061888 1078848 [(1061888, 1065280), (1065280, 1069184), (1069184, 1073664), (1073664, 1078848)] = true := by decide +kernel
private theorem chOk_5_1 : checkBochnerSegs 1078848 1111680 [(1078848, 1084928), (1084928, 1092160), (1092160, 1100928), (1100928, 1111680)] = true := by decide +kernel
private theorem chOk_5_2 : checkBochnerSegs 1111680 1194176 [(1111680, 1125120), (1125120, 1142208), (1142208, 1164480), (1164480, 1194176)] = true := by decide +kernel
private theorem chOk_5_3 : checkBochnerSegs 1194176 1510912 [(1194176, 1235072), (1235072, 1293184), (1293184, 1379008), (1379008, 1510912)] = true := by decide +kernel
private theorem chOk_5_4 : checkBochnerSegs 1510912 1927552 [(1510912, 1694016), (1694016, 1811200), (1811200, 1882944), (1882944, 1927552)] = true := by decide +kernel
theorem bochShardOk_5 (ξ : ℝ) (hlo : fixedVal bochBase ((1061888 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((1927552 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((1078848 : Int) * gridStep)
  · exact checkBochnerSegs_sound 1061888 1078848 _ chOk_5_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((1111680 : Int) * gridStep)
    · exact checkBochnerSegs_sound 1078848 1111680 _ chOk_5_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((1194176 : Int) * gridStep)
      · exact checkBochnerSegs_sound 1111680 1194176 _ chOk_5_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((1510912 : Int) * gridStep)
        · exact checkBochnerSegs_sound 1194176 1510912 _ chOk_5_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 1510912 1927552 _ chOk_5_4 ξ hlo hhi

end C100a
