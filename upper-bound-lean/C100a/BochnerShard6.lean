module

public import C100a.BochnerSound
import C100a.BochnerShard4

@[expose] public section

namespace C100a

private theorem chOk_6_0 : checkBochnerSegs 1927552 1991936 [(1927552, 1955584), (1955584, 1973376), (1973376, 1984704), (1984704, 1991936)] = true := by decide +kernel
private theorem chOk_6_1 : checkBochnerSegs 1991936 2003328 [(1991936, 1996608), (1996608, 1999680), (1999680, 2001792), (2001792, 2003328)] = true := by decide +kernel
private theorem chOk_6_2 : checkBochnerSegs 2003328 2009984 [(2003328, 2004736), (2004736, 2006144), (2006144, 2007744), (2007744, 2009984)] = true := by decide +kernel
private theorem chOk_6_3 : checkBochnerSegs 2009984 2037952 [(2009984, 2013248), (2013248, 2018240), (2018240, 2025984), (2025984, 2037952)] = true := by decide +kernel
private theorem chOk_6_4 : checkBochnerSegs 2037952 2193472 [(2037952, 2056448), (2056448, 2084992), (2084992, 2128512), (2128512, 2193472)] = true := by decide +kernel
theorem bochShardOk_6 (ξ : ℝ) (hlo : fixedVal bochBase ((1927552 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((2193472 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((1991936 : Int) * gridStep)
  · exact checkBochnerSegs_sound 1927552 1991936 _ chOk_6_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((2003328 : Int) * gridStep)
    · exact checkBochnerSegs_sound 1991936 2003328 _ chOk_6_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((2009984 : Int) * gridStep)
      · exact checkBochnerSegs_sound 2003328 2009984 _ chOk_6_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((2037952 : Int) * gridStep)
        · exact checkBochnerSegs_sound 2009984 2037952 _ chOk_6_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 2037952 2193472 _ chOk_6_4 ξ hlo hhi

end C100a
