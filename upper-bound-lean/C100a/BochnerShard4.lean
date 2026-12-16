module

public import C100a.BochnerSound

@[expose] public section

namespace C100a

private theorem chOk_4_0 : checkBochnerSegs 1027200 1032576 [(1027200, 1028544), (1028544, 1029888), (1029888, 1031232), (1031232, 1032576)] = true := by decide +kernel
private theorem chOk_4_1 : checkBochnerSegs 1032576 1038080 [(1032576, 1033920), (1033920, 1035264), (1035264, 1036672), (1036672, 1038080)] = true := by decide +kernel
private theorem chOk_4_2 : checkBochnerSegs 1038080 1044096 [(1038080, 1039488), (1039488, 1040960), (1040960, 1042496), (1042496, 1044096)] = true := by decide +kernel
private theorem chOk_4_3 : checkBochnerSegs 1044096 1051520 [(1044096, 1045760), (1045760, 1047552), (1047552, 1049472), (1049472, 1051520)] = true := by decide +kernel
private theorem chOk_4_4 : checkBochnerSegs 1051520 1061888 [(1051520, 1053760), (1053760, 1056192), (1056192, 1058880), (1058880, 1061888)] = true := by decide +kernel
theorem bochShardOk_4 (ξ : ℝ) (hlo : fixedVal bochBase ((1027200 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((1061888 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((1032576 : Int) * gridStep)
  · exact checkBochnerSegs_sound 1027200 1032576 _ chOk_4_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((1038080 : Int) * gridStep)
    · exact checkBochnerSegs_sound 1032576 1038080 _ chOk_4_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((1044096 : Int) * gridStep)
      · exact checkBochnerSegs_sound 1038080 1044096 _ chOk_4_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((1051520 : Int) * gridStep)
        · exact checkBochnerSegs_sound 1044096 1051520 _ chOk_4_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 1051520 1061888 _ chOk_4_4 ξ hlo hhi

end C100a
