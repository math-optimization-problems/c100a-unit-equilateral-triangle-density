module

public import C100a.BochnerSound
public import C100a.BochnerShard0
public import C100a.BochnerShard1
public import C100a.BochnerShard2
public import C100a.BochnerShard3
public import C100a.BochnerShard4
public import C100a.BochnerShard5
public import C100a.BochnerShard6
public import C100a.BochnerShard7
public import C100a.BochnerShard8
public import C100a.BochnerShard9
public import C100a.BochnerShard10
public import C100a.BochnerShard11
public import C100a.BochnerShard12
public import C100a.BochnerShard13
public import C100a.BochnerShard14
public import C100a.BochnerShard15
public import C100a.BochnerShard16
public import C100a.BochnerShard17
public import C100a.BochnerShard18
public import C100a.BochnerShard19
public import C100a.BochnerShard20
public import C100a.BochnerShard21
public import C100a.BochnerShard22
public import C100a.BochnerShard23
public import C100a.BochnerShard24
public import C100a.BochnerShard25
public import C100a.BochnerShard26
import Mathlib.Tactic.Linarith

@[expose] public section

namespace C100a

theorem bochnerG_nonneg (ξ : ℝ) (hξ : 0 ≤ ξ) : 0 ≤ bochnerG ξ := by
  have h0 : fixedVal bochBase ((0 : Int) * gridStep) = 0 := by simp [fixedVal]
  have hTail : fixedVal bochBase ((53739520 : Int) * gridStep) = 205 := by
    unfold fixedVal bochBase gridStep; norm_num
  by_cases ht : (205 : ℝ) ≤ ξ
  · exact bochner_tail_nonneg ξ ht
  · have hhi : ξ ≤ fixedVal bochBase ((53739520 : Int) * gridStep) := by linarith
    have hlo : fixedVal bochBase ((0 : Int) * gridStep) ≤ ξ := by linarith
    by_cases h1 : ξ ≤ fixedVal bochBase ((933888 : Int) * gridStep)
    · exact checkBochnerSegs_sound 0 933888 bochSegs_0 bochShardOk_0 ξ hlo h1
    · have hlo := le_of_not_ge h1
      by_cases h2 : ξ ≤ fixedVal bochBase ((980480 : Int) * gridStep)
      · exact checkBochnerSegs_sound 933888 980480 bochSegs_1 bochShardOk_1 ξ hlo h2
      · have hlo := le_of_not_ge h2
        by_cases h3 : ξ ≤ fixedVal bochBase ((1007616 : Int) * gridStep)
        · exact checkBochnerSegs_sound 980480 1007616 bochSegs_2 bochShardOk_2 ξ hlo h3
        · have hlo := le_of_not_ge h3
          by_cases h4 : ξ ≤ fixedVal bochBase ((1835008 : Int) * gridStep)
          · exact checkBochnerSegs_sound 1007616 1835008 bochSegs_3 bochShardOk_3 ξ hlo h4
          · have hlo := le_of_not_ge h4
            by_cases h5 : ξ ≤ fixedVal bochBase ((2719744 : Int) * gridStep)
            · exact checkBochnerSegs_sound 1835008 2719744 bochSegs_4 bochShardOk_4 ξ hlo h5
            · have hlo := le_of_not_ge h5
              by_cases h6 : ξ ≤ fixedVal bochBase ((2785280 : Int) * gridStep)
              · exact checkBochnerSegs_sound 2719744 2785280 bochSegs_5 bochShardOk_5 ξ hlo h6
              · have hlo := le_of_not_ge h6
                by_cases h7 : ξ ≤ fixedVal bochBase ((3801088 : Int) * gridStep)
                · exact checkBochnerSegs_sound 2785280 3801088 bochSegs_6 bochShardOk_6 ξ hlo h7
                · have hlo := le_of_not_ge h7
                  by_cases h8 : ξ ≤ fixedVal bochBase ((4505600 : Int) * gridStep)
                  · exact checkBochnerSegs_sound 3801088 4505600 bochSegs_7 bochShardOk_7 ξ hlo h8
                  · have hlo := le_of_not_ge h8
                    by_cases h9 : ξ ≤ fixedVal bochBase ((4579328 : Int) * gridStep)
                    · exact checkBochnerSegs_sound 4505600 4579328 bochSegs_8 bochShardOk_8 ξ hlo h9
                    · have hlo := le_of_not_ge h9
                      by_cases h10 : ξ ≤ fixedVal bochBase ((5242880 : Int) * gridStep)
                      · exact checkBochnerSegs_sound 4579328 5242880 bochSegs_9 bochShardOk_9 ξ hlo h10
                      · have hlo := le_of_not_ge h10
                        by_cases h11 : ξ ≤ fixedVal bochBase ((6017024 : Int) * gridStep)
                        · exact checkBochnerSegs_sound 5242880 6017024 bochSegs_10 bochShardOk_10 ξ hlo h11
                        · have hlo := le_of_not_ge h11
                          by_cases h12 : ξ ≤ fixedVal bochBase ((6225920 : Int) * gridStep)
                          · exact checkBochnerSegs_sound 6017024 6225920 bochSegs_11 bochShardOk_11 ξ hlo h12
                          · have hlo := le_of_not_ge h12
                            by_cases h13 : ξ ≤ fixedVal bochBase ((7405568 : Int) * gridStep)
                            · exact checkBochnerSegs_sound 6225920 7405568 bochSegs_12 bochShardOk_12 ξ hlo h13
                            · have hlo := le_of_not_ge h13
                              by_cases h14 : ξ ≤ fixedVal bochBase ((8486912 : Int) * gridStep)
                              · exact checkBochnerSegs_sound 7405568 8486912 bochSegs_13 bochShardOk_13 ξ hlo h14
                              · have hlo := le_of_not_ge h14
                                by_cases h15 : ξ ≤ fixedVal bochBase ((8634368 : Int) * gridStep)
                                · exact checkBochnerSegs_sound 8486912 8634368 bochSegs_14 bochShardOk_14 ξ hlo h15
                                · have hlo := le_of_not_ge h15
                                  by_cases h16 : ξ ≤ fixedVal bochBase ((9371648 : Int) * gridStep)
                                  · exact checkBochnerSegs_sound 8634368 9371648 bochSegs_15 bochShardOk_15 ξ hlo h16
                                  · have hlo := le_of_not_ge h16
                                    by_cases h17 : ξ ≤ fixedVal bochBase ((9609216 : Int) * gridStep)
                                    · exact checkBochnerSegs_sound 9371648 9609216 bochSegs_16 bochShardOk_16 ξ hlo h17
                                    · have hlo := le_of_not_ge h17
                                      by_cases h18 : ξ ≤ fixedVal bochBase ((10485760 : Int) * gridStep)
                                      · exact checkBochnerSegs_sound 9609216 10485760 bochSegs_17 bochShardOk_17 ξ hlo h18
                                      · have hlo := le_of_not_ge h18
                                        by_cases h19 : ξ ≤ fixedVal bochBase ((12713984 : Int) * gridStep)
                                        · exact checkBochnerSegs_sound 10485760 12713984 bochSegs_18 bochShardOk_18 ξ hlo h19
                                        · have hlo := le_of_not_ge h19
                                          by_cases h20 : ξ ≤ fixedVal bochBase ((15990784 : Int) * gridStep)
                                          · exact checkBochnerSegs_sound 12713984 15990784 bochSegs_19 bochShardOk_19 ξ hlo h20
                                          · have hlo := le_of_not_ge h20
                                            by_cases h21 : ξ ≤ fixedVal bochBase ((19922944 : Int) * gridStep)
                                            · exact checkBochnerSegs_sound 15990784 19922944 bochSegs_20 bochShardOk_20 ξ hlo h21
                                            · have hlo := le_of_not_ge h21
                                              by_cases h22 : ξ ≤ fixedVal bochBase ((24379392 : Int) * gridStep)
                                              · exact checkBochnerSegs_sound 19922944 24379392 bochSegs_21 bochShardOk_21 ξ hlo h22
                                              · have hlo := le_of_not_ge h22
                                                by_cases h23 : ξ ≤ fixedVal bochBase ((28966912 : Int) * gridStep)
                                                · exact checkBochnerSegs_sound 24379392 28966912 bochSegs_22 bochShardOk_22 ξ hlo h23
                                                · have hlo := le_of_not_ge h23
                                                  by_cases h24 : ξ ≤ fixedVal bochBase ((34865152 : Int) * gridStep)
                                                  · exact checkBochnerSegs_sound 28966912 34865152 bochSegs_23 bochShardOk_23 ξ hlo h24
                                                  · have hlo := le_of_not_ge h24
                                                    by_cases h25 : ξ ≤ fixedVal bochBase ((41680896 : Int) * gridStep)
                                                    · exact checkBochnerSegs_sound 34865152 41680896 bochSegs_24 bochShardOk_24 ξ hlo h25
                                                    · have hlo := le_of_not_ge h25
                                                      by_cases h26 : ξ ≤ fixedVal bochBase ((49020928 : Int) * gridStep)
                                                      · exact checkBochnerSegs_sound 41680896 49020928 bochSegs_25 bochShardOk_25 ξ hlo h26
                                                      · have hlo := le_of_not_ge h26
                                                        exact checkBochnerSegs_sound 49020928 53739520 bochSegs_26 bochShardOk_26 ξ hlo hhi

end C100a
