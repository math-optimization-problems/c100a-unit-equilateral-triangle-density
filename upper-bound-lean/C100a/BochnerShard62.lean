module

public import C100a.BochnerSound
import C100a.BochnerShard60

@[expose] public section

namespace C100a

private theorem chOk_62_0 : checkBochnerSegs 147691200 149287552 [(147691200, 148013632), (148013632, 148480064), (148480064, 148924160), (148924160, 149287552)] = true := by decide +kernel
private theorem chOk_62_1 : checkBochnerSegs 149287552 150746368 [(149287552, 149643968), (149643968, 150017280), (150017280, 150392192), (150392192, 150746368)] = true := by decide +kernel
private theorem chOk_62_2 : checkBochnerSegs 150746368 152406848 [(150746368, 151165376), (151165376, 151533824), (151533824, 152068224), (152068224, 152406848)] = true := by decide +kernel
private theorem chOk_62_3 : checkBochnerSegs 152406848 153879168 [(152406848, 152661568), (152661568, 152979200), (152979200, 153429760), (153429760, 153879168)] = true := by decide +kernel
theorem bochShardOk_62 (ξ : ℝ) (hlo : fixedVal bochBase ((147691200 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((153879168 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((149287552 : Int) * gridStep)
  · exact checkBochnerSegs_sound 147691200 149287552 _ chOk_62_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((150746368 : Int) * gridStep)
    · exact checkBochnerSegs_sound 149287552 150746368 _ chOk_62_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((152406848 : Int) * gridStep)
      · exact checkBochnerSegs_sound 150746368 152406848 _ chOk_62_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 152406848 153879168 _ chOk_62_3 ξ hlo hhi

end C100a
