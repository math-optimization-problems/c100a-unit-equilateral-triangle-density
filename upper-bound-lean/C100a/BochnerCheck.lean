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
public import C100a.BochnerShard27
public import C100a.BochnerShard28
public import C100a.BochnerShard29
public import C100a.BochnerShard30
public import C100a.BochnerShard31
public import C100a.BochnerShard32
public import C100a.BochnerShard33
public import C100a.BochnerShard34
public import C100a.BochnerShard35
public import C100a.BochnerShard36
public import C100a.BochnerShard37
public import C100a.BochnerShard38
public import C100a.BochnerShard39
public import C100a.BochnerShard40
public import C100a.BochnerShard41
public import C100a.BochnerShard42
public import C100a.BochnerShard43
public import C100a.BochnerShard44
public import C100a.BochnerShard45
public import C100a.BochnerShard46
public import C100a.BochnerShard47
public import C100a.BochnerShard48
public import C100a.BochnerShard49
public import C100a.BochnerShard50
public import C100a.BochnerShard51
public import C100a.BochnerShard52
public import C100a.BochnerShard53
public import C100a.BochnerShard54
public import C100a.BochnerShard55
public import C100a.BochnerShard56
public import C100a.BochnerShard57
public import C100a.BochnerShard58
public import C100a.BochnerShard59
public import C100a.BochnerShard60
public import C100a.BochnerShard61
public import C100a.BochnerShard62
public import C100a.BochnerShard63
import Mathlib.Tactic.Linarith

@[expose] public section

namespace C100a

theorem bochnerG_nonneg (ξ : ℝ) (hξ : 0 ≤ ξ) : 0 ≤ bochnerG ξ := by
  have h0 : fixedVal bochBase ((0 : Int) * gridStep) = 0 := by simp [fixedVal]
  have hTail : fixedVal bochBase ((159907840 : Int) * gridStep) = 610 := by
    unfold fixedVal bochBase gridStep; norm_num
  by_cases ht : (610 : ℝ) ≤ ξ
  · exact bochner_tail_nonneg ξ ht
  · have hhi : ξ ≤ fixedVal bochBase ((159907840 : Int) * gridStep) := by linarith
    have hlo : fixedVal bochBase ((0 : Int) * gridStep) ≤ ξ := by linarith
    by_cases h_0_31 : ξ ≤ fixedVal bochBase ((24394752 : Int) * gridStep)
    · have hhi := h_0_31
      by_cases h_0_15 : ξ ≤ fixedVal bochBase ((9366912 : Int) * gridStep)
      · have hhi := h_0_15
        by_cases h_0_7 : ξ ≤ fixedVal bochBase ((2795968 : Int) * gridStep)
        · have hhi := h_0_7
          by_cases h_0_3 : ξ ≤ fixedVal bochBase ((1027200 : Int) * gridStep)
          · have hhi := h_0_3
            by_cases h_0_1 : ξ ≤ fixedVal bochBase ((979712 : Int) * gridStep)
            · have hhi := h_0_1
              by_cases h_0_0 : ξ ≤ fixedVal bochBase ((928128 : Int) * gridStep)
              · have hhi := h_0_0
                exact bochShardOk_0 ξ hlo hhi
              · have hlo := le_of_not_ge h_0_0
                exact bochShardOk_1 ξ hlo hhi
            · have hlo := le_of_not_ge h_0_1
              by_cases h_2_2 : ξ ≤ fixedVal bochBase ((999424 : Int) * gridStep)
              · have hhi := h_2_2
                exact bochShardOk_2 ξ hlo hhi
              · have hlo := le_of_not_ge h_2_2
                exact bochShardOk_3 ξ hlo hhi
          · have hlo := le_of_not_ge h_0_3
            by_cases h_4_5 : ξ ≤ fixedVal bochBase ((1927552 : Int) * gridStep)
            · have hhi := h_4_5
              by_cases h_4_4 : ξ ≤ fixedVal bochBase ((1061888 : Int) * gridStep)
              · have hhi := h_4_4
                exact bochShardOk_4 ξ hlo hhi
              · have hlo := le_of_not_ge h_4_4
                exact bochShardOk_5 ξ hlo hhi
            · have hlo := le_of_not_ge h_4_5
              by_cases h_6_6 : ξ ≤ fixedVal bochBase ((2193472 : Int) * gridStep)
              · have hhi := h_6_6
                exact bochShardOk_6 ξ hlo hhi
              · have hlo := le_of_not_ge h_6_6
                exact bochShardOk_7 ξ hlo hhi
        · have hlo := le_of_not_ge h_0_7
          by_cases h_8_11 : ξ ≤ fixedVal bochBase ((5667968 : Int) * gridStep)
          · have hhi := h_8_11
            by_cases h_8_9 : ξ ≤ fixedVal bochBase ((4623872 : Int) * gridStep)
            · have hhi := h_8_9
              by_cases h_8_8 : ξ ≤ fixedVal bochBase ((3445696 : Int) * gridStep)
              · have hhi := h_8_8
                exact bochShardOk_8 ξ hlo hhi
              · have hlo := le_of_not_ge h_8_8
                exact bochShardOk_9 ξ hlo hhi
            · have hlo := le_of_not_ge h_8_9
              by_cases h_10_10 : ξ ≤ fixedVal bochBase ((4666432 : Int) * gridStep)
              · have hhi := h_10_10
                exact bochShardOk_10 ξ hlo hhi
              · have hlo := le_of_not_ge h_10_10
                exact bochShardOk_11 ξ hlo hhi
          · have hlo := le_of_not_ge h_8_11
            by_cases h_12_13 : ξ ≤ fixedVal bochBase ((6115520 : Int) * gridStep)
            · have hhi := h_12_13
              by_cases h_12_12 : ξ ≤ fixedVal bochBase ((6063232 : Int) * gridStep)
              · have hhi := h_12_12
                exact bochShardOk_12 ξ hlo hhi
              · have hlo := le_of_not_ge h_12_12
                exact bochShardOk_13 ξ hlo hhi
            · have hlo := le_of_not_ge h_12_13
              by_cases h_14_14 : ξ ≤ fixedVal bochBase ((7650432 : Int) * gridStep)
              · have hhi := h_14_14
                exact bochShardOk_14 ξ hlo hhi
              · have hlo := le_of_not_ge h_14_14
                exact bochShardOk_15 ξ hlo hhi
      · have hlo := le_of_not_ge h_0_15
        by_cases h_16_23 : ξ ≤ fixedVal bochBase ((13269440 : Int) * gridStep)
        · have hhi := h_16_23
          by_cases h_16_19 : ξ ≤ fixedVal bochBase ((10947456 : Int) * gridStep)
          · have hhi := h_16_19
            by_cases h_16_17 : ξ ≤ fixedVal bochBase ((9567680 : Int) * gridStep)
            · have hhi := h_16_17
              by_cases h_16_16 : ξ ≤ fixedVal bochBase ((9559744 : Int) * gridStep)
              · have hhi := h_16_16
                exact bochShardOk_16 ξ hlo hhi
              · have hlo := le_of_not_ge h_16_16
                exact bochShardOk_17 ξ hlo hhi
            · have hlo := le_of_not_ge h_16_17
              by_cases h_18_18 : ξ ≤ fixedVal bochBase ((9901056 : Int) * gridStep)
              · have hhi := h_18_18
                exact bochShardOk_18 ξ hlo hhi
              · have hlo := le_of_not_ge h_18_18
                exact bochShardOk_19 ξ hlo hhi
          · have hlo := le_of_not_ge h_16_19
            by_cases h_20_21 : ξ ≤ fixedVal bochBase ((10969088 : Int) * gridStep)
            · have hhi := h_20_21
              by_cases h_20_20 : ξ ≤ fixedVal bochBase ((10958016 : Int) * gridStep)
              · have hhi := h_20_20
                exact bochShardOk_20 ξ hlo hhi
              · have hlo := le_of_not_ge h_20_20
                exact bochShardOk_21 ξ hlo hhi
            · have hlo := le_of_not_ge h_20_21
              by_cases h_22_22 : ξ ≤ fixedVal bochBase ((12122624 : Int) * gridStep)
              · have hhi := h_22_22
                exact bochShardOk_22 ξ hlo hhi
              · have hlo := le_of_not_ge h_22_22
                exact bochShardOk_23 ξ hlo hhi
        · have hlo := le_of_not_ge h_16_23
          by_cases h_24_27 : ξ ≤ fixedVal bochBase ((17008064 : Int) * gridStep)
          · have hhi := h_24_27
            by_cases h_24_25 : ξ ≤ fixedVal bochBase ((15847616 : Int) * gridStep)
            · have hhi := h_24_25
              by_cases h_24_24 : ξ ≤ fixedVal bochBase ((14369280 : Int) * gridStep)
              · have hhi := h_24_24
                exact bochShardOk_24 ξ hlo hhi
              · have hlo := le_of_not_ge h_24_24
                exact bochShardOk_25 ξ hlo hhi
            · have hlo := le_of_not_ge h_24_25
              by_cases h_26_26 : ξ ≤ fixedVal bochBase ((16046144 : Int) * gridStep)
              · have hhi := h_26_26
                exact bochShardOk_26 ξ hlo hhi
              · have hlo := le_of_not_ge h_26_26
                exact bochShardOk_27 ξ hlo hhi
          · have hlo := le_of_not_ge h_24_27
            by_cases h_28_29 : ξ ≤ fixedVal bochBase ((20484736 : Int) * gridStep)
            · have hhi := h_28_29
              by_cases h_28_28 : ξ ≤ fixedVal bochBase ((18694848 : Int) * gridStep)
              · have hhi := h_28_28
                exact bochShardOk_28 ξ hlo hhi
              · have hlo := le_of_not_ge h_28_28
                exact bochShardOk_29 ξ hlo hhi
            · have hlo := le_of_not_ge h_28_29
              by_cases h_30_30 : ξ ≤ fixedVal bochBase ((22497792 : Int) * gridStep)
              · have hhi := h_30_30
                exact bochShardOk_30 ξ hlo hhi
              · have hlo := le_of_not_ge h_30_30
                exact bochShardOk_31 ξ hlo hhi
    · have hlo := le_of_not_ge h_0_31
      by_cases h_32_47 : ξ ≤ fixedVal bochBase ((74493760 : Int) * gridStep)
      · have hhi := h_32_47
        by_cases h_32_39 : ξ ≤ fixedVal bochBase ((45243392 : Int) * gridStep)
        · have hhi := h_32_39
          by_cases h_32_35 : ξ ≤ fixedVal bochBase ((34072512 : Int) * gridStep)
          · have hhi := h_32_35
            by_cases h_32_33 : ξ ≤ fixedVal bochBase ((28958272 : Int) * gridStep)
            · have hhi := h_32_33
              by_cases h_32_32 : ξ ≤ fixedVal bochBase ((27082176 : Int) * gridStep)
              · have hhi := h_32_32
                exact bochShardOk_32 ξ hlo hhi
              · have hlo := le_of_not_ge h_32_32
                exact bochShardOk_33 ξ hlo hhi
            · have hlo := le_of_not_ge h_32_33
              by_cases h_34_34 : ξ ≤ fixedVal bochBase ((31583104 : Int) * gridStep)
              · have hhi := h_34_34
                exact bochShardOk_34 ξ hlo hhi
              · have hlo := le_of_not_ge h_34_34
                exact bochShardOk_35 ξ hlo hhi
          · have hlo := le_of_not_ge h_32_35
            by_cases h_36_37 : ξ ≤ fixedVal bochBase ((39323328 : Int) * gridStep)
            · have hhi := h_36_37
              by_cases h_36_36 : ξ ≤ fixedVal bochBase ((36826880 : Int) * gridStep)
              · have hhi := h_36_36
                exact bochShardOk_36 ξ hlo hhi
              · have hlo := le_of_not_ge h_36_36
                exact bochShardOk_37 ξ hlo hhi
            · have hlo := le_of_not_ge h_36_37
              by_cases h_38_38 : ξ ≤ fixedVal bochBase ((42216256 : Int) * gridStep)
              · have hhi := h_38_38
                exact bochShardOk_38 ξ hlo hhi
              · have hlo := le_of_not_ge h_38_38
                exact bochShardOk_39 ξ hlo hhi
        · have hlo := le_of_not_ge h_32_39
          by_cases h_40_43 : ξ ≤ fixedVal bochBase ((58777792 : Int) * gridStep)
          · have hhi := h_40_43
            by_cases h_40_41 : ξ ≤ fixedVal bochBase ((51554944 : Int) * gridStep)
            · have hhi := h_40_41
              by_cases h_40_40 : ξ ≤ fixedVal bochBase ((48236160 : Int) * gridStep)
              · have hhi := h_40_40
                exact bochShardOk_40 ξ hlo hhi
              · have hlo := le_of_not_ge h_40_40
                exact bochShardOk_41 ξ hlo hhi
            · have hlo := le_of_not_ge h_40_41
              by_cases h_42_42 : ξ ≤ fixedVal bochBase ((54996352 : Int) * gridStep)
              · have hhi := h_42_42
                exact bochShardOk_42 ξ hlo hhi
              · have hlo := le_of_not_ge h_42_42
                exact bochShardOk_43 ξ hlo hhi
          · have hlo := le_of_not_ge h_40_43
            by_cases h_44_45 : ξ ≤ fixedVal bochBase ((66843136 : Int) * gridStep)
            · have hhi := h_44_45
              by_cases h_44_44 : ξ ≤ fixedVal bochBase ((62823488 : Int) * gridStep)
              · have hhi := h_44_44
                exact bochShardOk_44 ξ hlo hhi
              · have hlo := le_of_not_ge h_44_44
                exact bochShardOk_45 ξ hlo hhi
            · have hlo := le_of_not_ge h_44_45
              by_cases h_46_46 : ξ ≤ fixedVal bochBase ((70358848 : Int) * gridStep)
              · have hhi := h_46_46
                exact bochShardOk_46 ξ hlo hhi
              · have hlo := le_of_not_ge h_46_46
                exact bochShardOk_47 ξ hlo hhi
      · have hlo := le_of_not_ge h_32_47
        by_cases h_48_55 : ξ ≤ fixedVal bochBase ((113133376 : Int) * gridStep)
        · have hhi := h_48_55
          by_cases h_48_51 : ξ ≤ fixedVal bochBase ((92842496 : Int) * gridStep)
          · have hhi := h_48_51
            by_cases h_48_49 : ξ ≤ fixedVal bochBase ((83591936 : Int) * gridStep)
            · have hhi := h_48_49
              by_cases h_48_48 : ξ ≤ fixedVal bochBase ((78761792 : Int) * gridStep)
              · have hhi := h_48_48
                exact bochShardOk_48 ξ hlo hhi
              · have hlo := le_of_not_ge h_48_48
                exact bochShardOk_49 ξ hlo hhi
            · have hlo := le_of_not_ge h_48_49
              by_cases h_50_50 : ξ ≤ fixedVal bochBase ((88143168 : Int) * gridStep)
              · have hhi := h_50_50
                exact bochShardOk_50 ξ hlo hhi
              · have hlo := le_of_not_ge h_50_50
                exact bochShardOk_51 ξ hlo hhi
          · have hlo := le_of_not_ge h_48_51
            by_cases h_52_53 : ξ ≤ fixedVal bochBase ((102411008 : Int) * gridStep)
            · have hhi := h_52_53
              by_cases h_52_52 : ξ ≤ fixedVal bochBase ((97341632 : Int) * gridStep)
              · have hhi := h_52_52
                exact bochShardOk_52 ξ hlo hhi
              · have hlo := le_of_not_ge h_52_52
                exact bochShardOk_53 ξ hlo hhi
            · have hlo := le_of_not_ge h_52_53
              by_cases h_54_54 : ξ ≤ fixedVal bochBase ((107610176 : Int) * gridStep)
              · have hhi := h_54_54
                exact bochShardOk_54 ξ hlo hhi
              · have hlo := le_of_not_ge h_54_54
                exact bochShardOk_55 ξ hlo hhi
        · have hlo := le_of_not_ge h_48_55
          by_cases h_56_59 : ξ ≤ fixedVal bochBase ((135662656 : Int) * gridStep)
          · have hhi := h_56_59
            by_cases h_56_57 : ξ ≤ fixedVal bochBase ((123936576 : Int) * gridStep)
            · have hhi := h_56_57
              by_cases h_56_56 : ξ ≤ fixedVal bochBase ((118473024 : Int) * gridStep)
              · have hhi := h_56_56
                exact bochShardOk_56 ξ hlo hhi
              · have hlo := le_of_not_ge h_56_56
                exact bochShardOk_57 ξ hlo hhi
            · have hlo := le_of_not_ge h_56_57
              by_cases h_58_58 : ξ ≤ fixedVal bochBase ((129643968 : Int) * gridStep)
              · have hhi := h_58_58
                exact bochShardOk_58 ξ hlo hhi
              · have hlo := le_of_not_ge h_58_58
                exact bochShardOk_59 ξ hlo hhi
          · have hlo := le_of_not_ge h_56_59
            by_cases h_60_61 : ξ ≤ fixedVal bochBase ((147691200 : Int) * gridStep)
            · have hhi := h_60_61
              by_cases h_60_60 : ξ ≤ fixedVal bochBase ((141772544 : Int) * gridStep)
              · have hhi := h_60_60
                exact bochShardOk_60 ξ hlo hhi
              · have hlo := le_of_not_ge h_60_60
                exact bochShardOk_61 ξ hlo hhi
            · have hlo := le_of_not_ge h_60_61
              by_cases h_62_62 : ξ ≤ fixedVal bochBase ((153879168 : Int) * gridStep)
              · have hhi := h_62_62
                exact bochShardOk_62 ξ hlo hhi
              · have hlo := le_of_not_ge h_62_62
                exact bochShardOk_63 ξ hlo hhi

end C100a
