module

public import C100a.CombVerify

@[expose] public section

namespace C100a

def allTransfersShards : List (List (Nat × Nat × List Nat × List Nat × Nat × Nat)) := [
  transfersW_0, transfersW_1, transfersW_2, transfersW_3, transfersW_4, transfersW_5, transfersW_6, transfersW_7, transfersW_8, transfersW_9, transfersW_10, transfersW_11, transfersW_12, transfersW_13, transfersW_14, transfersW_15, transfersW_16, transfersW_17, transfersW_18, transfersW_19, transfersW_20, transfersW_21, transfersW_22, transfersW_23, transfersW_24, transfersW_25, transfersW_26, transfersW_27, transfersW_28, transfersW_29, transfersW_30, transfersW_31
]

theorem trsLenOk : (allTransfersShards.all fun ts => decide (ts.length ≤ 24)) = true := by decide +kernel

theorem aggLenOk_0 : aggWMC_0_0.length ≤ 32768 ∧ aggWMCL_0_0.length ≤ 32768 ∧ aggWMC_0_1.length ≤ 32768 ∧ aggWMCL_0_1.length ≤ 32768 ∧ aggWMC_0_2.length ≤ 32768 ∧ aggWMCL_0_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_1 : aggWMC_1_0.length ≤ 32768 ∧ aggWMCL_1_0.length ≤ 32768 ∧ aggWMC_1_1.length ≤ 32768 ∧ aggWMCL_1_1.length ≤ 32768 ∧ aggWMC_1_2.length ≤ 32768 ∧ aggWMCL_1_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_2 : aggWMC_2_0.length ≤ 32768 ∧ aggWMCL_2_0.length ≤ 32768 ∧ aggWMC_2_1.length ≤ 32768 ∧ aggWMCL_2_1.length ≤ 32768 ∧ aggWMC_2_2.length ≤ 32768 ∧ aggWMCL_2_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_3 : aggWMC_3_0.length ≤ 32768 ∧ aggWMCL_3_0.length ≤ 32768 ∧ aggWMC_3_1.length ≤ 32768 ∧ aggWMCL_3_1.length ≤ 32768 ∧ aggWMC_3_2.length ≤ 32768 ∧ aggWMCL_3_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_4 : aggWMC_4_0.length ≤ 32768 ∧ aggWMCL_4_0.length ≤ 32768 ∧ aggWMC_4_1.length ≤ 32768 ∧ aggWMCL_4_1.length ≤ 32768 ∧ aggWMC_4_2.length ≤ 32768 ∧ aggWMCL_4_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_5 : aggWMC_5_0.length ≤ 32768 ∧ aggWMCL_5_0.length ≤ 32768 ∧ aggWMC_5_1.length ≤ 32768 ∧ aggWMCL_5_1.length ≤ 32768 ∧ aggWMC_5_2.length ≤ 32768 ∧ aggWMCL_5_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_6 : aggWMC_6_0.length ≤ 32768 ∧ aggWMCL_6_0.length ≤ 32768 ∧ aggWMC_6_1.length ≤ 32768 ∧ aggWMCL_6_1.length ≤ 32768 ∧ aggWMC_6_2.length ≤ 32768 ∧ aggWMCL_6_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_7 : aggWMC_7_0.length ≤ 32768 ∧ aggWMCL_7_0.length ≤ 32768 ∧ aggWMC_7_1.length ≤ 32768 ∧ aggWMCL_7_1.length ≤ 32768 ∧ aggWMC_7_2.length ≤ 32768 ∧ aggWMCL_7_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_8 : aggWMC_8_0.length ≤ 32768 ∧ aggWMCL_8_0.length ≤ 32768 ∧ aggWMC_8_1.length ≤ 32768 ∧ aggWMCL_8_1.length ≤ 32768 ∧ aggWMC_8_2.length ≤ 32768 ∧ aggWMCL_8_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_9 : aggWMC_9_0.length ≤ 32768 ∧ aggWMCL_9_0.length ≤ 32768 ∧ aggWMC_9_1.length ≤ 32768 ∧ aggWMCL_9_1.length ≤ 32768 ∧ aggWMC_9_2.length ≤ 32768 ∧ aggWMCL_9_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_10 : aggWMC_10_0.length ≤ 32768 ∧ aggWMCL_10_0.length ≤ 32768 ∧ aggWMC_10_1.length ≤ 32768 ∧ aggWMCL_10_1.length ≤ 32768 ∧ aggWMC_10_2.length ≤ 32768 ∧ aggWMCL_10_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_11 : aggWMC_11_0.length ≤ 32768 ∧ aggWMCL_11_0.length ≤ 32768 ∧ aggWMC_11_1.length ≤ 32768 ∧ aggWMCL_11_1.length ≤ 32768 ∧ aggWMC_11_2.length ≤ 32768 ∧ aggWMCL_11_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_12 : aggWMC_12_0.length ≤ 32768 ∧ aggWMCL_12_0.length ≤ 32768 ∧ aggWMC_12_1.length ≤ 32768 ∧ aggWMCL_12_1.length ≤ 32768 ∧ aggWMC_12_2.length ≤ 32768 ∧ aggWMCL_12_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_13 : aggWMC_13_0.length ≤ 32768 ∧ aggWMCL_13_0.length ≤ 32768 ∧ aggWMC_13_1.length ≤ 32768 ∧ aggWMCL_13_1.length ≤ 32768 ∧ aggWMC_13_2.length ≤ 32768 ∧ aggWMCL_13_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_14 : aggWMC_14_0.length ≤ 32768 ∧ aggWMCL_14_0.length ≤ 32768 ∧ aggWMC_14_1.length ≤ 32768 ∧ aggWMCL_14_1.length ≤ 32768 ∧ aggWMC_14_2.length ≤ 32768 ∧ aggWMCL_14_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_15 : aggWMC_15_0.length ≤ 32768 ∧ aggWMCL_15_0.length ≤ 32768 ∧ aggWMC_15_1.length ≤ 32768 ∧ aggWMCL_15_1.length ≤ 32768 ∧ aggWMC_15_2.length ≤ 32768 ∧ aggWMCL_15_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_16 : aggWMC_16_0.length ≤ 32768 ∧ aggWMCL_16_0.length ≤ 32768 ∧ aggWMC_16_1.length ≤ 32768 ∧ aggWMCL_16_1.length ≤ 32768 ∧ aggWMC_16_2.length ≤ 32768 ∧ aggWMCL_16_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_17 : aggWMC_17_0.length ≤ 32768 ∧ aggWMCL_17_0.length ≤ 32768 ∧ aggWMC_17_1.length ≤ 32768 ∧ aggWMCL_17_1.length ≤ 32768 ∧ aggWMC_17_2.length ≤ 32768 ∧ aggWMCL_17_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_18 : aggWMC_18_0.length ≤ 32768 ∧ aggWMCL_18_0.length ≤ 32768 ∧ aggWMC_18_1.length ≤ 32768 ∧ aggWMCL_18_1.length ≤ 32768 ∧ aggWMC_18_2.length ≤ 32768 ∧ aggWMCL_18_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_19 : aggWMC_19_0.length ≤ 32768 ∧ aggWMCL_19_0.length ≤ 32768 ∧ aggWMC_19_1.length ≤ 32768 ∧ aggWMCL_19_1.length ≤ 32768 ∧ aggWMC_19_2.length ≤ 32768 ∧ aggWMCL_19_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_20 : aggWMC_20_0.length ≤ 32768 ∧ aggWMCL_20_0.length ≤ 32768 ∧ aggWMC_20_1.length ≤ 32768 ∧ aggWMCL_20_1.length ≤ 32768 ∧ aggWMC_20_2.length ≤ 32768 ∧ aggWMCL_20_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_21 : aggWMC_21_0.length ≤ 32768 ∧ aggWMCL_21_0.length ≤ 32768 ∧ aggWMC_21_1.length ≤ 32768 ∧ aggWMCL_21_1.length ≤ 32768 ∧ aggWMC_21_2.length ≤ 32768 ∧ aggWMCL_21_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_22 : aggWMC_22_0.length ≤ 32768 ∧ aggWMCL_22_0.length ≤ 32768 ∧ aggWMC_22_1.length ≤ 32768 ∧ aggWMCL_22_1.length ≤ 32768 ∧ aggWMC_22_2.length ≤ 32768 ∧ aggWMCL_22_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_23 : aggWMC_23_0.length ≤ 32768 ∧ aggWMCL_23_0.length ≤ 32768 ∧ aggWMC_23_1.length ≤ 32768 ∧ aggWMCL_23_1.length ≤ 32768 ∧ aggWMC_23_2.length ≤ 32768 ∧ aggWMCL_23_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_24 : aggWMC_24_0.length ≤ 32768 ∧ aggWMCL_24_0.length ≤ 32768 ∧ aggWMC_24_1.length ≤ 32768 ∧ aggWMCL_24_1.length ≤ 32768 ∧ aggWMC_24_2.length ≤ 32768 ∧ aggWMCL_24_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_25 : aggWMC_25_0.length ≤ 32768 ∧ aggWMCL_25_0.length ≤ 32768 ∧ aggWMC_25_1.length ≤ 32768 ∧ aggWMCL_25_1.length ≤ 32768 ∧ aggWMC_25_2.length ≤ 32768 ∧ aggWMCL_25_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_26 : aggWMC_26_0.length ≤ 32768 ∧ aggWMCL_26_0.length ≤ 32768 ∧ aggWMC_26_1.length ≤ 32768 ∧ aggWMCL_26_1.length ≤ 32768 ∧ aggWMC_26_2.length ≤ 32768 ∧ aggWMCL_26_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_27 : aggWMC_27_0.length ≤ 32768 ∧ aggWMCL_27_0.length ≤ 32768 ∧ aggWMC_27_1.length ≤ 32768 ∧ aggWMCL_27_1.length ≤ 32768 ∧ aggWMC_27_2.length ≤ 32768 ∧ aggWMCL_27_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_28 : aggWMC_28_0.length ≤ 32768 ∧ aggWMCL_28_0.length ≤ 32768 ∧ aggWMC_28_1.length ≤ 32768 ∧ aggWMCL_28_1.length ≤ 32768 ∧ aggWMC_28_2.length ≤ 32768 ∧ aggWMCL_28_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_29 : aggWMC_29_0.length ≤ 32768 ∧ aggWMCL_29_0.length ≤ 32768 ∧ aggWMC_29_1.length ≤ 32768 ∧ aggWMCL_29_1.length ≤ 32768 ∧ aggWMC_29_2.length ≤ 32768 ∧ aggWMCL_29_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_30 : aggWMC_30_0.length ≤ 32768 ∧ aggWMCL_30_0.length ≤ 32768 ∧ aggWMC_30_1.length ≤ 32768 ∧ aggWMCL_30_1.length ≤ 32768 ∧ aggWMC_30_2.length ≤ 32768 ∧ aggWMCL_30_2.length ≤ 32768 := by decide +kernel
theorem aggLenOk_31 : aggWMC_31_0.length ≤ 32768 ∧ aggWMCL_31_0.length ≤ 32768 ∧ aggWMC_31_1.length ≤ 32768 ∧ aggWMCL_31_1.length ≤ 32768 ∧ aggWMC_31_2.length ≤ 32768 ∧ aggWMCL_31_2.length ≤ 32768 := by decide +kernel

theorem midLenOk_0_0 : midWMC_0_0.length + ([aggWMC_0_0, aggWMC_1_0, aggWMC_2_0, aggWMC_3_0].map List.length).sum ≤ 65536 ∧ midWMCL_0_0.length + ([aggWMCL_0_0, aggWMCL_1_0, aggWMCL_2_0, aggWMCL_3_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_0_1 : midWMC_0_1.length + ([aggWMC_0_1, aggWMC_1_1, aggWMC_2_1, aggWMC_3_1].map List.length).sum ≤ 65536 ∧ midWMCL_0_1.length + ([aggWMCL_0_1, aggWMCL_1_1, aggWMCL_2_1, aggWMCL_3_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_0_2 : midWMC_0_2.length + ([aggWMC_0_2, aggWMC_1_2, aggWMC_2_2, aggWMC_3_2].map List.length).sum ≤ 65536 ∧ midWMCL_0_2.length + ([aggWMCL_0_2, aggWMCL_1_2, aggWMCL_2_2, aggWMCL_3_2].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_1_0 : midWMC_1_0.length + ([aggWMC_4_0, aggWMC_5_0, aggWMC_6_0, aggWMC_7_0].map List.length).sum ≤ 65536 ∧ midWMCL_1_0.length + ([aggWMCL_4_0, aggWMCL_5_0, aggWMCL_6_0, aggWMCL_7_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_1_1 : midWMC_1_1.length + ([aggWMC_4_1, aggWMC_5_1, aggWMC_6_1, aggWMC_7_1].map List.length).sum ≤ 65536 ∧ midWMCL_1_1.length + ([aggWMCL_4_1, aggWMCL_5_1, aggWMCL_6_1, aggWMCL_7_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_1_2 : midWMC_1_2.length + ([aggWMC_4_2, aggWMC_5_2, aggWMC_6_2, aggWMC_7_2].map List.length).sum ≤ 65536 ∧ midWMCL_1_2.length + ([aggWMCL_4_2, aggWMCL_5_2, aggWMCL_6_2, aggWMCL_7_2].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_2_0 : midWMC_2_0.length + ([aggWMC_8_0, aggWMC_9_0, aggWMC_10_0, aggWMC_11_0].map List.length).sum ≤ 65536 ∧ midWMCL_2_0.length + ([aggWMCL_8_0, aggWMCL_9_0, aggWMCL_10_0, aggWMCL_11_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_2_1 : midWMC_2_1.length + ([aggWMC_8_1, aggWMC_9_1, aggWMC_10_1, aggWMC_11_1].map List.length).sum ≤ 65536 ∧ midWMCL_2_1.length + ([aggWMCL_8_1, aggWMCL_9_1, aggWMCL_10_1, aggWMCL_11_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_2_2 : midWMC_2_2.length + ([aggWMC_8_2, aggWMC_9_2, aggWMC_10_2, aggWMC_11_2].map List.length).sum ≤ 65536 ∧ midWMCL_2_2.length + ([aggWMCL_8_2, aggWMCL_9_2, aggWMCL_10_2, aggWMCL_11_2].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_3_0 : midWMC_3_0.length + ([aggWMC_12_0, aggWMC_13_0, aggWMC_14_0, aggWMC_15_0].map List.length).sum ≤ 65536 ∧ midWMCL_3_0.length + ([aggWMCL_12_0, aggWMCL_13_0, aggWMCL_14_0, aggWMCL_15_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_3_1 : midWMC_3_1.length + ([aggWMC_12_1, aggWMC_13_1, aggWMC_14_1, aggWMC_15_1].map List.length).sum ≤ 65536 ∧ midWMCL_3_1.length + ([aggWMCL_12_1, aggWMCL_13_1, aggWMCL_14_1, aggWMCL_15_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_3_2 : midWMC_3_2.length + ([aggWMC_12_2, aggWMC_13_2, aggWMC_14_2, aggWMC_15_2].map List.length).sum ≤ 65536 ∧ midWMCL_3_2.length + ([aggWMCL_12_2, aggWMCL_13_2, aggWMCL_14_2, aggWMCL_15_2].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_4_0 : midWMC_4_0.length + ([aggWMC_16_0, aggWMC_17_0, aggWMC_18_0, aggWMC_19_0].map List.length).sum ≤ 65536 ∧ midWMCL_4_0.length + ([aggWMCL_16_0, aggWMCL_17_0, aggWMCL_18_0, aggWMCL_19_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_4_1 : midWMC_4_1.length + ([aggWMC_16_1, aggWMC_17_1, aggWMC_18_1, aggWMC_19_1].map List.length).sum ≤ 65536 ∧ midWMCL_4_1.length + ([aggWMCL_16_1, aggWMCL_17_1, aggWMCL_18_1, aggWMCL_19_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_4_2 : midWMC_4_2.length + ([aggWMC_16_2, aggWMC_17_2, aggWMC_18_2, aggWMC_19_2].map List.length).sum ≤ 65536 ∧ midWMCL_4_2.length + ([aggWMCL_16_2, aggWMCL_17_2, aggWMCL_18_2, aggWMCL_19_2].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_5_0 : midWMC_5_0.length + ([aggWMC_20_0, aggWMC_21_0, aggWMC_22_0, aggWMC_23_0].map List.length).sum ≤ 65536 ∧ midWMCL_5_0.length + ([aggWMCL_20_0, aggWMCL_21_0, aggWMCL_22_0, aggWMCL_23_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_5_1 : midWMC_5_1.length + ([aggWMC_20_1, aggWMC_21_1, aggWMC_22_1, aggWMC_23_1].map List.length).sum ≤ 65536 ∧ midWMCL_5_1.length + ([aggWMCL_20_1, aggWMCL_21_1, aggWMCL_22_1, aggWMCL_23_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_5_2 : midWMC_5_2.length + ([aggWMC_20_2, aggWMC_21_2, aggWMC_22_2, aggWMC_23_2].map List.length).sum ≤ 65536 ∧ midWMCL_5_2.length + ([aggWMCL_20_2, aggWMCL_21_2, aggWMCL_22_2, aggWMCL_23_2].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_6_0 : midWMC_6_0.length + ([aggWMC_24_0, aggWMC_25_0, aggWMC_26_0, aggWMC_27_0].map List.length).sum ≤ 65536 ∧ midWMCL_6_0.length + ([aggWMCL_24_0, aggWMCL_25_0, aggWMCL_26_0, aggWMCL_27_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_6_1 : midWMC_6_1.length + ([aggWMC_24_1, aggWMC_25_1, aggWMC_26_1, aggWMC_27_1].map List.length).sum ≤ 65536 ∧ midWMCL_6_1.length + ([aggWMCL_24_1, aggWMCL_25_1, aggWMCL_26_1, aggWMCL_27_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_6_2 : midWMC_6_2.length + ([aggWMC_24_2, aggWMC_25_2, aggWMC_26_2, aggWMC_27_2].map List.length).sum ≤ 65536 ∧ midWMCL_6_2.length + ([aggWMCL_24_2, aggWMCL_25_2, aggWMCL_26_2, aggWMCL_27_2].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_7_0 : midWMC_7_0.length + ([aggWMC_28_0, aggWMC_29_0, aggWMC_30_0, aggWMC_31_0].map List.length).sum ≤ 65536 ∧ midWMCL_7_0.length + ([aggWMCL_28_0, aggWMCL_29_0, aggWMCL_30_0, aggWMCL_31_0].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_7_1 : midWMC_7_1.length + ([aggWMC_28_1, aggWMC_29_1, aggWMC_30_1, aggWMC_31_1].map List.length).sum ≤ 65536 ∧ midWMCL_7_1.length + ([aggWMCL_28_1, aggWMCL_29_1, aggWMCL_30_1, aggWMCL_31_1].map List.length).sum ≤ 65536 := by decide +kernel
theorem midLenOk_7_2 : midWMC_7_2.length + ([aggWMC_28_2, aggWMC_29_2, aggWMC_30_2, aggWMC_31_2].map List.length).sum ≤ 65536 ∧ midWMCL_7_2.length + ([aggWMCL_28_2, aggWMCL_29_2, aggWMCL_30_2, aggWMCL_31_2].map List.length).sum ≤ 65536 := by decide +kernel

theorem finalLenOk_0 : mCWMP0.length + ([spWMC_P0, midWMC_0_0, midWMC_1_0, midWMC_2_0, midWMC_3_0, midWMC_4_0, midWMC_5_0, midWMC_6_0, midWMC_7_0].map List.length).sum ≤ 65536 ∧ mCLWMP0.length + ([spWMCL_P0, midWMCL_0_0, midWMCL_1_0, midWMCL_2_0, midWMCL_3_0, midWMCL_4_0, midWMCL_5_0, midWMCL_6_0, midWMCL_7_0].map List.length).sum ≤ 65536 ∧ mCLWMP0.length ≤ 16384 ∧ isStrictlyAsc (mCLWMP0.map Prod.fst) = true := by decide +kernel
theorem finalLenOk_1 : mCWMP1.length + ([spWMC_P1, midWMC_0_1, midWMC_1_1, midWMC_2_1, midWMC_3_1, midWMC_4_1, midWMC_5_1, midWMC_6_1, midWMC_7_1].map List.length).sum ≤ 65536 ∧ mCLWMP1.length + ([spWMCL_P1, midWMCL_0_1, midWMCL_1_1, midWMCL_2_1, midWMCL_3_1, midWMCL_4_1, midWMCL_5_1, midWMCL_6_1, midWMCL_7_1].map List.length).sum ≤ 65536 ∧ mCLWMP1.length ≤ 16384 ∧ isStrictlyAsc (mCLWMP1.map Prod.fst) = true := by decide +kernel
theorem finalLenOk_2 : mCWMP2.length + ([spWMC_P2, midWMC_0_2, midWMC_1_2, midWMC_2_2, midWMC_3_2, midWMC_4_2, midWMC_5_2, midWMC_6_2, midWMC_7_2].map List.length).sum ≤ 65536 ∧ mCLWMP2.length + ([spWMCL_P2, midWMCL_0_2, midWMCL_1_2, midWMCL_2_2, midWMCL_3_2, midWMCL_4_2, midWMCL_5_2, midWMCL_6_2, midWMCL_7_2].map List.length).sum ≤ 65536 ∧ mCLWMP2.length ≤ 16384 ∧ isStrictlyAsc (mCLWMP2.map Prod.fst) = true := by decide +kernel

end C100a
