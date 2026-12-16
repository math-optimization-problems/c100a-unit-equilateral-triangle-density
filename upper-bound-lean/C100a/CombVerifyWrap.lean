module

public import C100a.CombMetaCheck
public import C100a.CombPairsSound
import Mathlib.Tactic

@[expose] public section

namespace C100a

open scoped Classical

theorem allTransfers_ok : ∀ tr ∈ allTransfersShards.flatten, checkOneTrW tr = true := by
  intro tr htr; rw [List.mem_flatten] at htr; rcases htr with ⟨ts, hts, hm⟩
  unfold allTransfersShards at hts; simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp congOk_0 tr hm
  · exact List.all_eq_true.mp congOk_1 tr hm
  · exact List.all_eq_true.mp congOk_2 tr hm
  · exact List.all_eq_true.mp congOk_3 tr hm
  · exact List.all_eq_true.mp congOk_4 tr hm
  · exact List.all_eq_true.mp congOk_5 tr hm
  · exact List.all_eq_true.mp congOk_6 tr hm
  · exact List.all_eq_true.mp congOk_7 tr hm
  · exact List.all_eq_true.mp congOk_8 tr hm
  · exact List.all_eq_true.mp congOk_9 tr hm
  · exact List.all_eq_true.mp congOk_10 tr hm
  · exact List.all_eq_true.mp congOk_11 tr hm
  · exact List.all_eq_true.mp congOk_12 tr hm
  · exact List.all_eq_true.mp congOk_13 tr hm
  · exact List.all_eq_true.mp congOk_14 tr hm
  · exact List.all_eq_true.mp congOk_15 tr hm
  · exact List.all_eq_true.mp congOk_16 tr hm
  · exact List.all_eq_true.mp congOk_17 tr hm
  · exact List.all_eq_true.mp congOk_18 tr hm
  · exact List.all_eq_true.mp congOk_19 tr hm
  · exact List.all_eq_true.mp congOk_20 tr hm
  · exact List.all_eq_true.mp congOk_21 tr hm
  · exact List.all_eq_true.mp congOk_22 tr hm
  · exact List.all_eq_true.mp congOk_23 tr hm
  · exact List.all_eq_true.mp congOk_24 tr hm
  · exact List.all_eq_true.mp congOk_25 tr hm
  · exact List.all_eq_true.mp congOk_26 tr hm
  · exact List.all_eq_true.mp congOk_27 tr hm
  · exact List.all_eq_true.mp congOk_28 tr hm
  · exact List.all_eq_true.mp congOk_29 tr hm
  · exact List.all_eq_true.mp congOk_30 tr hm
  · exact List.all_eq_true.mp congOk_31 tr hm

private theorem trs_len_i (i : Nat) (hi : i < 32) : (allTransfersShards.getD i []).length ≤ 24 :=
  of_decide_eq_true (List.all_eq_true.mp trsLenOk _ (by rw [list_getD_eq_getElem _ _ (by simpa [allTransfersShards] using hi)]; exact List.getElem_mem _))

private theorem list_sum_zero_eq (z : Zero Nat) (hz : @Zero.zero Nat z = 0) :
    ∀ (l : List Nat), @List.sum Nat instAddNat z l = @List.sum Nat instAddNat Nat.instMulZeroClass.toZero l
  | [] => by rw [@List.sum_nil Nat instAddNat z, @List.sum_nil Nat instAddNat Nat.instMulZeroClass.toZero]; exact hz
  | _ :: r => by rw [@List.sum_cons Nat instAddNat z, @List.sum_cons Nat instAddNat Nat.instMulZeroClass.toZero, list_sum_zero_eq z hz r]

private theorem wm_eval_sum (srcs : List (List (Nat × List (Nat × Nat)))) (tgt : List (Nat × List (Nat × Nat)))
    {z : Zero Nat} (hok : checkWMSum srcs tgt = true)
    (hl : tgt.length + @List.sum Nat instAddNat z (srcs.map List.length) ≤ 65536) (m : Nat)
    (hz : @Zero.zero Nat z = 0 := by rfl) :
    evalWM (unpackWMSparse tgt) m = (srcs.map fun s => evalWM (unpackWMSparse s) m).sum := by
  have hl' : tgt.length + @List.sum Nat instAddNat Nat.instMulZeroClass.toZero (srcs.map List.length) ≤ 65536 := by
    rwa [list_sum_zero_eq z hz] at hl
  have hcf := checkWMSum_sound srcs tgt hok hl'
  have hfl : ∀ k, wmCoeff (srcs.map unpackWMSparse).flatten k = (srcs.map fun s => wmCoeff (unpackWMSparse s) k).sum := fun k => by
    rw [wmCoeff_flatten, List.map_map]; rfl
  rw [evalWM_eq_of_wmCoeff_eq (fun k => (hcf k).trans (hfl k).symm) m]
  clear hok hl hl' hcf hfl hz; induction srcs with
  | nil => simp [evalWM]
  | cons s r ih => simp [List.flatten_cons, evalWM_append, ih]

theorem mono_decomp_C_0 (mk : Nat) :
    evalWM (unpackWMSparse mCWMP0) mk = evalWM (unpackWMSparse spWMC_P0) mk +
      (allTransfersShards.flatten.map fun tr => trSideEvalC 0 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mk +
        trSideEvalC 0 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mk).sum := by
  have hf := wm_eval_sum _ _ aggFinalOk_P0.1 finalLenOk_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf
  have hm0 := wm_eval_sum _ _ midOk_0_0.1 midLenOk_0_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm0
  have hm1 := wm_eval_sum _ _ midOk_1_0.1 midLenOk_1_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm1
  have hm2 := wm_eval_sum _ _ midOk_2_0.1 midLenOk_2_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm2
  have hm3 := wm_eval_sum _ _ midOk_3_0.1 midLenOk_3_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm3
  have hm4 := wm_eval_sum _ _ midOk_4_0.1 midLenOk_4_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm4
  have hm5 := wm_eval_sum _ _ midOk_5_0.1 midLenOk_5_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm5
  have hm6 := wm_eval_sum _ _ midOk_6_0.1 midLenOk_6_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm6
  have hm7 := wm_eval_sum _ _ midOk_7_0.1 midLenOk_7_0.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm7
  have ha0 := (checkAggShard_sound 0 (by omega) transfersW_0 aggWMC_0_0 aggWMCL_0_0 (by simpa [allTransfersShards] using trs_len_i 0 (by omega)) congOk_0 aggLenOk_0.1 aggLenOk_0.2.1 aggShardOk_0_0).1 mk
  have ha1 := (checkAggShard_sound 0 (by omega) transfersW_1 aggWMC_1_0 aggWMCL_1_0 (by simpa [allTransfersShards] using trs_len_i 1 (by omega)) congOk_1 aggLenOk_1.1 aggLenOk_1.2.1 aggShardOk_1_0).1 mk
  have ha2 := (checkAggShard_sound 0 (by omega) transfersW_2 aggWMC_2_0 aggWMCL_2_0 (by simpa [allTransfersShards] using trs_len_i 2 (by omega)) congOk_2 aggLenOk_2.1 aggLenOk_2.2.1 aggShardOk_2_0).1 mk
  have ha3 := (checkAggShard_sound 0 (by omega) transfersW_3 aggWMC_3_0 aggWMCL_3_0 (by simpa [allTransfersShards] using trs_len_i 3 (by omega)) congOk_3 aggLenOk_3.1 aggLenOk_3.2.1 aggShardOk_3_0).1 mk
  have ha4 := (checkAggShard_sound 0 (by omega) transfersW_4 aggWMC_4_0 aggWMCL_4_0 (by simpa [allTransfersShards] using trs_len_i 4 (by omega)) congOk_4 aggLenOk_4.1 aggLenOk_4.2.1 aggShardOk_4_0).1 mk
  have ha5 := (checkAggShard_sound 0 (by omega) transfersW_5 aggWMC_5_0 aggWMCL_5_0 (by simpa [allTransfersShards] using trs_len_i 5 (by omega)) congOk_5 aggLenOk_5.1 aggLenOk_5.2.1 aggShardOk_5_0).1 mk
  have ha6 := (checkAggShard_sound 0 (by omega) transfersW_6 aggWMC_6_0 aggWMCL_6_0 (by simpa [allTransfersShards] using trs_len_i 6 (by omega)) congOk_6 aggLenOk_6.1 aggLenOk_6.2.1 aggShardOk_6_0).1 mk
  have ha7 := (checkAggShard_sound 0 (by omega) transfersW_7 aggWMC_7_0 aggWMCL_7_0 (by simpa [allTransfersShards] using trs_len_i 7 (by omega)) congOk_7 aggLenOk_7.1 aggLenOk_7.2.1 aggShardOk_7_0).1 mk
  have ha8 := (checkAggShard_sound 0 (by omega) transfersW_8 aggWMC_8_0 aggWMCL_8_0 (by simpa [allTransfersShards] using trs_len_i 8 (by omega)) congOk_8 aggLenOk_8.1 aggLenOk_8.2.1 aggShardOk_8_0).1 mk
  have ha9 := (checkAggShard_sound 0 (by omega) transfersW_9 aggWMC_9_0 aggWMCL_9_0 (by simpa [allTransfersShards] using trs_len_i 9 (by omega)) congOk_9 aggLenOk_9.1 aggLenOk_9.2.1 aggShardOk_9_0).1 mk
  have ha10 := (checkAggShard_sound 0 (by omega) transfersW_10 aggWMC_10_0 aggWMCL_10_0 (by simpa [allTransfersShards] using trs_len_i 10 (by omega)) congOk_10 aggLenOk_10.1 aggLenOk_10.2.1 aggShardOk_10_0).1 mk
  have ha11 := (checkAggShard_sound 0 (by omega) transfersW_11 aggWMC_11_0 aggWMCL_11_0 (by simpa [allTransfersShards] using trs_len_i 11 (by omega)) congOk_11 aggLenOk_11.1 aggLenOk_11.2.1 aggShardOk_11_0).1 mk
  have ha12 := (checkAggShard_sound 0 (by omega) transfersW_12 aggWMC_12_0 aggWMCL_12_0 (by simpa [allTransfersShards] using trs_len_i 12 (by omega)) congOk_12 aggLenOk_12.1 aggLenOk_12.2.1 aggShardOk_12_0).1 mk
  have ha13 := (checkAggShard_sound 0 (by omega) transfersW_13 aggWMC_13_0 aggWMCL_13_0 (by simpa [allTransfersShards] using trs_len_i 13 (by omega)) congOk_13 aggLenOk_13.1 aggLenOk_13.2.1 aggShardOk_13_0).1 mk
  have ha14 := (checkAggShard_sound 0 (by omega) transfersW_14 aggWMC_14_0 aggWMCL_14_0 (by simpa [allTransfersShards] using trs_len_i 14 (by omega)) congOk_14 aggLenOk_14.1 aggLenOk_14.2.1 aggShardOk_14_0).1 mk
  have ha15 := (checkAggShard_sound 0 (by omega) transfersW_15 aggWMC_15_0 aggWMCL_15_0 (by simpa [allTransfersShards] using trs_len_i 15 (by omega)) congOk_15 aggLenOk_15.1 aggLenOk_15.2.1 aggShardOk_15_0).1 mk
  have ha16 := (checkAggShard_sound 0 (by omega) transfersW_16 aggWMC_16_0 aggWMCL_16_0 (by simpa [allTransfersShards] using trs_len_i 16 (by omega)) congOk_16 aggLenOk_16.1 aggLenOk_16.2.1 aggShardOk_16_0).1 mk
  have ha17 := (checkAggShard_sound 0 (by omega) transfersW_17 aggWMC_17_0 aggWMCL_17_0 (by simpa [allTransfersShards] using trs_len_i 17 (by omega)) congOk_17 aggLenOk_17.1 aggLenOk_17.2.1 aggShardOk_17_0).1 mk
  have ha18 := (checkAggShard_sound 0 (by omega) transfersW_18 aggWMC_18_0 aggWMCL_18_0 (by simpa [allTransfersShards] using trs_len_i 18 (by omega)) congOk_18 aggLenOk_18.1 aggLenOk_18.2.1 aggShardOk_18_0).1 mk
  have ha19 := (checkAggShard_sound 0 (by omega) transfersW_19 aggWMC_19_0 aggWMCL_19_0 (by simpa [allTransfersShards] using trs_len_i 19 (by omega)) congOk_19 aggLenOk_19.1 aggLenOk_19.2.1 aggShardOk_19_0).1 mk
  have ha20 := (checkAggShard_sound 0 (by omega) transfersW_20 aggWMC_20_0 aggWMCL_20_0 (by simpa [allTransfersShards] using trs_len_i 20 (by omega)) congOk_20 aggLenOk_20.1 aggLenOk_20.2.1 aggShardOk_20_0).1 mk
  have ha21 := (checkAggShard_sound 0 (by omega) transfersW_21 aggWMC_21_0 aggWMCL_21_0 (by simpa [allTransfersShards] using trs_len_i 21 (by omega)) congOk_21 aggLenOk_21.1 aggLenOk_21.2.1 aggShardOk_21_0).1 mk
  have ha22 := (checkAggShard_sound 0 (by omega) transfersW_22 aggWMC_22_0 aggWMCL_22_0 (by simpa [allTransfersShards] using trs_len_i 22 (by omega)) congOk_22 aggLenOk_22.1 aggLenOk_22.2.1 aggShardOk_22_0).1 mk
  have ha23 := (checkAggShard_sound 0 (by omega) transfersW_23 aggWMC_23_0 aggWMCL_23_0 (by simpa [allTransfersShards] using trs_len_i 23 (by omega)) congOk_23 aggLenOk_23.1 aggLenOk_23.2.1 aggShardOk_23_0).1 mk
  have ha24 := (checkAggShard_sound 0 (by omega) transfersW_24 aggWMC_24_0 aggWMCL_24_0 (by simpa [allTransfersShards] using trs_len_i 24 (by omega)) congOk_24 aggLenOk_24.1 aggLenOk_24.2.1 aggShardOk_24_0).1 mk
  have ha25 := (checkAggShard_sound 0 (by omega) transfersW_25 aggWMC_25_0 aggWMCL_25_0 (by simpa [allTransfersShards] using trs_len_i 25 (by omega)) congOk_25 aggLenOk_25.1 aggLenOk_25.2.1 aggShardOk_25_0).1 mk
  have ha26 := (checkAggShard_sound 0 (by omega) transfersW_26 aggWMC_26_0 aggWMCL_26_0 (by simpa [allTransfersShards] using trs_len_i 26 (by omega)) congOk_26 aggLenOk_26.1 aggLenOk_26.2.1 aggShardOk_26_0).1 mk
  have ha27 := (checkAggShard_sound 0 (by omega) transfersW_27 aggWMC_27_0 aggWMCL_27_0 (by simpa [allTransfersShards] using trs_len_i 27 (by omega)) congOk_27 aggLenOk_27.1 aggLenOk_27.2.1 aggShardOk_27_0).1 mk
  have ha28 := (checkAggShard_sound 0 (by omega) transfersW_28 aggWMC_28_0 aggWMCL_28_0 (by simpa [allTransfersShards] using trs_len_i 28 (by omega)) congOk_28 aggLenOk_28.1 aggLenOk_28.2.1 aggShardOk_28_0).1 mk
  have ha29 := (checkAggShard_sound 0 (by omega) transfersW_29 aggWMC_29_0 aggWMCL_29_0 (by simpa [allTransfersShards] using trs_len_i 29 (by omega)) congOk_29 aggLenOk_29.1 aggLenOk_29.2.1 aggShardOk_29_0).1 mk
  have ha30 := (checkAggShard_sound 0 (by omega) transfersW_30 aggWMC_30_0 aggWMCL_30_0 (by simpa [allTransfersShards] using trs_len_i 30 (by omega)) congOk_30 aggLenOk_30.1 aggLenOk_30.2.1 aggShardOk_30_0).1 mk
  have ha31 := (checkAggShard_sound 0 (by omega) transfersW_31 aggWMC_31_0 aggWMCL_31_0 (by simpa [allTransfersShards] using trs_len_i 31 (by omega)) congOk_31 aggLenOk_31.1 aggLenOk_31.2.1 aggShardOk_31_0).1 mk
  unfold allTransfersShards; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
  rw [hf, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, ha28, ha29, ha30, ha31]; omega

theorem mono_decomp_CL_0 (mk : Nat) :
    evalWM (unpackWMSparse mCLWMP0) mk = evalWM (unpackWMSparse spWMCL_P0) mk +
      (allTransfersShards.flatten.map fun tr => trSideEvalCL 0 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mk +
        trSideEvalCL 0 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mk).sum := by
  have hf := wm_eval_sum _ _ aggFinalOk_P0.2 finalLenOk_0.2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf
  have hm0 := wm_eval_sum _ _ midOk_0_0.2 midLenOk_0_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm0
  have hm1 := wm_eval_sum _ _ midOk_1_0.2 midLenOk_1_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm1
  have hm2 := wm_eval_sum _ _ midOk_2_0.2 midLenOk_2_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm2
  have hm3 := wm_eval_sum _ _ midOk_3_0.2 midLenOk_3_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm3
  have hm4 := wm_eval_sum _ _ midOk_4_0.2 midLenOk_4_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm4
  have hm5 := wm_eval_sum _ _ midOk_5_0.2 midLenOk_5_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm5
  have hm6 := wm_eval_sum _ _ midOk_6_0.2 midLenOk_6_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm6
  have hm7 := wm_eval_sum _ _ midOk_7_0.2 midLenOk_7_0.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm7
  have ha0 := (checkAggShard_sound 0 (by omega) transfersW_0 aggWMC_0_0 aggWMCL_0_0 (by simpa [allTransfersShards] using trs_len_i 0 (by omega)) congOk_0 aggLenOk_0.1 aggLenOk_0.2.1 aggShardOk_0_0).2 mk
  have ha1 := (checkAggShard_sound 0 (by omega) transfersW_1 aggWMC_1_0 aggWMCL_1_0 (by simpa [allTransfersShards] using trs_len_i 1 (by omega)) congOk_1 aggLenOk_1.1 aggLenOk_1.2.1 aggShardOk_1_0).2 mk
  have ha2 := (checkAggShard_sound 0 (by omega) transfersW_2 aggWMC_2_0 aggWMCL_2_0 (by simpa [allTransfersShards] using trs_len_i 2 (by omega)) congOk_2 aggLenOk_2.1 aggLenOk_2.2.1 aggShardOk_2_0).2 mk
  have ha3 := (checkAggShard_sound 0 (by omega) transfersW_3 aggWMC_3_0 aggWMCL_3_0 (by simpa [allTransfersShards] using trs_len_i 3 (by omega)) congOk_3 aggLenOk_3.1 aggLenOk_3.2.1 aggShardOk_3_0).2 mk
  have ha4 := (checkAggShard_sound 0 (by omega) transfersW_4 aggWMC_4_0 aggWMCL_4_0 (by simpa [allTransfersShards] using trs_len_i 4 (by omega)) congOk_4 aggLenOk_4.1 aggLenOk_4.2.1 aggShardOk_4_0).2 mk
  have ha5 := (checkAggShard_sound 0 (by omega) transfersW_5 aggWMC_5_0 aggWMCL_5_0 (by simpa [allTransfersShards] using trs_len_i 5 (by omega)) congOk_5 aggLenOk_5.1 aggLenOk_5.2.1 aggShardOk_5_0).2 mk
  have ha6 := (checkAggShard_sound 0 (by omega) transfersW_6 aggWMC_6_0 aggWMCL_6_0 (by simpa [allTransfersShards] using trs_len_i 6 (by omega)) congOk_6 aggLenOk_6.1 aggLenOk_6.2.1 aggShardOk_6_0).2 mk
  have ha7 := (checkAggShard_sound 0 (by omega) transfersW_7 aggWMC_7_0 aggWMCL_7_0 (by simpa [allTransfersShards] using trs_len_i 7 (by omega)) congOk_7 aggLenOk_7.1 aggLenOk_7.2.1 aggShardOk_7_0).2 mk
  have ha8 := (checkAggShard_sound 0 (by omega) transfersW_8 aggWMC_8_0 aggWMCL_8_0 (by simpa [allTransfersShards] using trs_len_i 8 (by omega)) congOk_8 aggLenOk_8.1 aggLenOk_8.2.1 aggShardOk_8_0).2 mk
  have ha9 := (checkAggShard_sound 0 (by omega) transfersW_9 aggWMC_9_0 aggWMCL_9_0 (by simpa [allTransfersShards] using trs_len_i 9 (by omega)) congOk_9 aggLenOk_9.1 aggLenOk_9.2.1 aggShardOk_9_0).2 mk
  have ha10 := (checkAggShard_sound 0 (by omega) transfersW_10 aggWMC_10_0 aggWMCL_10_0 (by simpa [allTransfersShards] using trs_len_i 10 (by omega)) congOk_10 aggLenOk_10.1 aggLenOk_10.2.1 aggShardOk_10_0).2 mk
  have ha11 := (checkAggShard_sound 0 (by omega) transfersW_11 aggWMC_11_0 aggWMCL_11_0 (by simpa [allTransfersShards] using trs_len_i 11 (by omega)) congOk_11 aggLenOk_11.1 aggLenOk_11.2.1 aggShardOk_11_0).2 mk
  have ha12 := (checkAggShard_sound 0 (by omega) transfersW_12 aggWMC_12_0 aggWMCL_12_0 (by simpa [allTransfersShards] using trs_len_i 12 (by omega)) congOk_12 aggLenOk_12.1 aggLenOk_12.2.1 aggShardOk_12_0).2 mk
  have ha13 := (checkAggShard_sound 0 (by omega) transfersW_13 aggWMC_13_0 aggWMCL_13_0 (by simpa [allTransfersShards] using trs_len_i 13 (by omega)) congOk_13 aggLenOk_13.1 aggLenOk_13.2.1 aggShardOk_13_0).2 mk
  have ha14 := (checkAggShard_sound 0 (by omega) transfersW_14 aggWMC_14_0 aggWMCL_14_0 (by simpa [allTransfersShards] using trs_len_i 14 (by omega)) congOk_14 aggLenOk_14.1 aggLenOk_14.2.1 aggShardOk_14_0).2 mk
  have ha15 := (checkAggShard_sound 0 (by omega) transfersW_15 aggWMC_15_0 aggWMCL_15_0 (by simpa [allTransfersShards] using trs_len_i 15 (by omega)) congOk_15 aggLenOk_15.1 aggLenOk_15.2.1 aggShardOk_15_0).2 mk
  have ha16 := (checkAggShard_sound 0 (by omega) transfersW_16 aggWMC_16_0 aggWMCL_16_0 (by simpa [allTransfersShards] using trs_len_i 16 (by omega)) congOk_16 aggLenOk_16.1 aggLenOk_16.2.1 aggShardOk_16_0).2 mk
  have ha17 := (checkAggShard_sound 0 (by omega) transfersW_17 aggWMC_17_0 aggWMCL_17_0 (by simpa [allTransfersShards] using trs_len_i 17 (by omega)) congOk_17 aggLenOk_17.1 aggLenOk_17.2.1 aggShardOk_17_0).2 mk
  have ha18 := (checkAggShard_sound 0 (by omega) transfersW_18 aggWMC_18_0 aggWMCL_18_0 (by simpa [allTransfersShards] using trs_len_i 18 (by omega)) congOk_18 aggLenOk_18.1 aggLenOk_18.2.1 aggShardOk_18_0).2 mk
  have ha19 := (checkAggShard_sound 0 (by omega) transfersW_19 aggWMC_19_0 aggWMCL_19_0 (by simpa [allTransfersShards] using trs_len_i 19 (by omega)) congOk_19 aggLenOk_19.1 aggLenOk_19.2.1 aggShardOk_19_0).2 mk
  have ha20 := (checkAggShard_sound 0 (by omega) transfersW_20 aggWMC_20_0 aggWMCL_20_0 (by simpa [allTransfersShards] using trs_len_i 20 (by omega)) congOk_20 aggLenOk_20.1 aggLenOk_20.2.1 aggShardOk_20_0).2 mk
  have ha21 := (checkAggShard_sound 0 (by omega) transfersW_21 aggWMC_21_0 aggWMCL_21_0 (by simpa [allTransfersShards] using trs_len_i 21 (by omega)) congOk_21 aggLenOk_21.1 aggLenOk_21.2.1 aggShardOk_21_0).2 mk
  have ha22 := (checkAggShard_sound 0 (by omega) transfersW_22 aggWMC_22_0 aggWMCL_22_0 (by simpa [allTransfersShards] using trs_len_i 22 (by omega)) congOk_22 aggLenOk_22.1 aggLenOk_22.2.1 aggShardOk_22_0).2 mk
  have ha23 := (checkAggShard_sound 0 (by omega) transfersW_23 aggWMC_23_0 aggWMCL_23_0 (by simpa [allTransfersShards] using trs_len_i 23 (by omega)) congOk_23 aggLenOk_23.1 aggLenOk_23.2.1 aggShardOk_23_0).2 mk
  have ha24 := (checkAggShard_sound 0 (by omega) transfersW_24 aggWMC_24_0 aggWMCL_24_0 (by simpa [allTransfersShards] using trs_len_i 24 (by omega)) congOk_24 aggLenOk_24.1 aggLenOk_24.2.1 aggShardOk_24_0).2 mk
  have ha25 := (checkAggShard_sound 0 (by omega) transfersW_25 aggWMC_25_0 aggWMCL_25_0 (by simpa [allTransfersShards] using trs_len_i 25 (by omega)) congOk_25 aggLenOk_25.1 aggLenOk_25.2.1 aggShardOk_25_0).2 mk
  have ha26 := (checkAggShard_sound 0 (by omega) transfersW_26 aggWMC_26_0 aggWMCL_26_0 (by simpa [allTransfersShards] using trs_len_i 26 (by omega)) congOk_26 aggLenOk_26.1 aggLenOk_26.2.1 aggShardOk_26_0).2 mk
  have ha27 := (checkAggShard_sound 0 (by omega) transfersW_27 aggWMC_27_0 aggWMCL_27_0 (by simpa [allTransfersShards] using trs_len_i 27 (by omega)) congOk_27 aggLenOk_27.1 aggLenOk_27.2.1 aggShardOk_27_0).2 mk
  have ha28 := (checkAggShard_sound 0 (by omega) transfersW_28 aggWMC_28_0 aggWMCL_28_0 (by simpa [allTransfersShards] using trs_len_i 28 (by omega)) congOk_28 aggLenOk_28.1 aggLenOk_28.2.1 aggShardOk_28_0).2 mk
  have ha29 := (checkAggShard_sound 0 (by omega) transfersW_29 aggWMC_29_0 aggWMCL_29_0 (by simpa [allTransfersShards] using trs_len_i 29 (by omega)) congOk_29 aggLenOk_29.1 aggLenOk_29.2.1 aggShardOk_29_0).2 mk
  have ha30 := (checkAggShard_sound 0 (by omega) transfersW_30 aggWMC_30_0 aggWMCL_30_0 (by simpa [allTransfersShards] using trs_len_i 30 (by omega)) congOk_30 aggLenOk_30.1 aggLenOk_30.2.1 aggShardOk_30_0).2 mk
  have ha31 := (checkAggShard_sound 0 (by omega) transfersW_31 aggWMC_31_0 aggWMCL_31_0 (by simpa [allTransfersShards] using trs_len_i 31 (by omega)) congOk_31 aggLenOk_31.1 aggLenOk_31.2.1 aggShardOk_31_0).2 mk
  unfold allTransfersShards; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
  rw [hf, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, ha28, ha29, ha30, ha31]; omega

theorem mono_decomp_C_1 (mk : Nat) :
    evalWM (unpackWMSparse mCWMP1) mk = evalWM (unpackWMSparse spWMC_P1) mk +
      (allTransfersShards.flatten.map fun tr => trSideEvalC 1 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mk +
        trSideEvalC 1 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mk).sum := by
  have hf := wm_eval_sum _ _ aggFinalOk_P1.1 finalLenOk_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf
  have hm0 := wm_eval_sum _ _ midOk_0_1.1 midLenOk_0_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm0
  have hm1 := wm_eval_sum _ _ midOk_1_1.1 midLenOk_1_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm1
  have hm2 := wm_eval_sum _ _ midOk_2_1.1 midLenOk_2_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm2
  have hm3 := wm_eval_sum _ _ midOk_3_1.1 midLenOk_3_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm3
  have hm4 := wm_eval_sum _ _ midOk_4_1.1 midLenOk_4_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm4
  have hm5 := wm_eval_sum _ _ midOk_5_1.1 midLenOk_5_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm5
  have hm6 := wm_eval_sum _ _ midOk_6_1.1 midLenOk_6_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm6
  have hm7 := wm_eval_sum _ _ midOk_7_1.1 midLenOk_7_1.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm7
  have ha0 := (checkAggShard_sound 1 (by omega) transfersW_0 aggWMC_0_1 aggWMCL_0_1 (by simpa [allTransfersShards] using trs_len_i 0 (by omega)) congOk_0 aggLenOk_0.2.2.1 aggLenOk_0.2.2.2.1 aggShardOk_0_1).1 mk
  have ha1 := (checkAggShard_sound 1 (by omega) transfersW_1 aggWMC_1_1 aggWMCL_1_1 (by simpa [allTransfersShards] using trs_len_i 1 (by omega)) congOk_1 aggLenOk_1.2.2.1 aggLenOk_1.2.2.2.1 aggShardOk_1_1).1 mk
  have ha2 := (checkAggShard_sound 1 (by omega) transfersW_2 aggWMC_2_1 aggWMCL_2_1 (by simpa [allTransfersShards] using trs_len_i 2 (by omega)) congOk_2 aggLenOk_2.2.2.1 aggLenOk_2.2.2.2.1 aggShardOk_2_1).1 mk
  have ha3 := (checkAggShard_sound 1 (by omega) transfersW_3 aggWMC_3_1 aggWMCL_3_1 (by simpa [allTransfersShards] using trs_len_i 3 (by omega)) congOk_3 aggLenOk_3.2.2.1 aggLenOk_3.2.2.2.1 aggShardOk_3_1).1 mk
  have ha4 := (checkAggShard_sound 1 (by omega) transfersW_4 aggWMC_4_1 aggWMCL_4_1 (by simpa [allTransfersShards] using trs_len_i 4 (by omega)) congOk_4 aggLenOk_4.2.2.1 aggLenOk_4.2.2.2.1 aggShardOk_4_1).1 mk
  have ha5 := (checkAggShard_sound 1 (by omega) transfersW_5 aggWMC_5_1 aggWMCL_5_1 (by simpa [allTransfersShards] using trs_len_i 5 (by omega)) congOk_5 aggLenOk_5.2.2.1 aggLenOk_5.2.2.2.1 aggShardOk_5_1).1 mk
  have ha6 := (checkAggShard_sound 1 (by omega) transfersW_6 aggWMC_6_1 aggWMCL_6_1 (by simpa [allTransfersShards] using trs_len_i 6 (by omega)) congOk_6 aggLenOk_6.2.2.1 aggLenOk_6.2.2.2.1 aggShardOk_6_1).1 mk
  have ha7 := (checkAggShard_sound 1 (by omega) transfersW_7 aggWMC_7_1 aggWMCL_7_1 (by simpa [allTransfersShards] using trs_len_i 7 (by omega)) congOk_7 aggLenOk_7.2.2.1 aggLenOk_7.2.2.2.1 aggShardOk_7_1).1 mk
  have ha8 := (checkAggShard_sound 1 (by omega) transfersW_8 aggWMC_8_1 aggWMCL_8_1 (by simpa [allTransfersShards] using trs_len_i 8 (by omega)) congOk_8 aggLenOk_8.2.2.1 aggLenOk_8.2.2.2.1 aggShardOk_8_1).1 mk
  have ha9 := (checkAggShard_sound 1 (by omega) transfersW_9 aggWMC_9_1 aggWMCL_9_1 (by simpa [allTransfersShards] using trs_len_i 9 (by omega)) congOk_9 aggLenOk_9.2.2.1 aggLenOk_9.2.2.2.1 aggShardOk_9_1).1 mk
  have ha10 := (checkAggShard_sound 1 (by omega) transfersW_10 aggWMC_10_1 aggWMCL_10_1 (by simpa [allTransfersShards] using trs_len_i 10 (by omega)) congOk_10 aggLenOk_10.2.2.1 aggLenOk_10.2.2.2.1 aggShardOk_10_1).1 mk
  have ha11 := (checkAggShard_sound 1 (by omega) transfersW_11 aggWMC_11_1 aggWMCL_11_1 (by simpa [allTransfersShards] using trs_len_i 11 (by omega)) congOk_11 aggLenOk_11.2.2.1 aggLenOk_11.2.2.2.1 aggShardOk_11_1).1 mk
  have ha12 := (checkAggShard_sound 1 (by omega) transfersW_12 aggWMC_12_1 aggWMCL_12_1 (by simpa [allTransfersShards] using trs_len_i 12 (by omega)) congOk_12 aggLenOk_12.2.2.1 aggLenOk_12.2.2.2.1 aggShardOk_12_1).1 mk
  have ha13 := (checkAggShard_sound 1 (by omega) transfersW_13 aggWMC_13_1 aggWMCL_13_1 (by simpa [allTransfersShards] using trs_len_i 13 (by omega)) congOk_13 aggLenOk_13.2.2.1 aggLenOk_13.2.2.2.1 aggShardOk_13_1).1 mk
  have ha14 := (checkAggShard_sound 1 (by omega) transfersW_14 aggWMC_14_1 aggWMCL_14_1 (by simpa [allTransfersShards] using trs_len_i 14 (by omega)) congOk_14 aggLenOk_14.2.2.1 aggLenOk_14.2.2.2.1 aggShardOk_14_1).1 mk
  have ha15 := (checkAggShard_sound 1 (by omega) transfersW_15 aggWMC_15_1 aggWMCL_15_1 (by simpa [allTransfersShards] using trs_len_i 15 (by omega)) congOk_15 aggLenOk_15.2.2.1 aggLenOk_15.2.2.2.1 aggShardOk_15_1).1 mk
  have ha16 := (checkAggShard_sound 1 (by omega) transfersW_16 aggWMC_16_1 aggWMCL_16_1 (by simpa [allTransfersShards] using trs_len_i 16 (by omega)) congOk_16 aggLenOk_16.2.2.1 aggLenOk_16.2.2.2.1 aggShardOk_16_1).1 mk
  have ha17 := (checkAggShard_sound 1 (by omega) transfersW_17 aggWMC_17_1 aggWMCL_17_1 (by simpa [allTransfersShards] using trs_len_i 17 (by omega)) congOk_17 aggLenOk_17.2.2.1 aggLenOk_17.2.2.2.1 aggShardOk_17_1).1 mk
  have ha18 := (checkAggShard_sound 1 (by omega) transfersW_18 aggWMC_18_1 aggWMCL_18_1 (by simpa [allTransfersShards] using trs_len_i 18 (by omega)) congOk_18 aggLenOk_18.2.2.1 aggLenOk_18.2.2.2.1 aggShardOk_18_1).1 mk
  have ha19 := (checkAggShard_sound 1 (by omega) transfersW_19 aggWMC_19_1 aggWMCL_19_1 (by simpa [allTransfersShards] using trs_len_i 19 (by omega)) congOk_19 aggLenOk_19.2.2.1 aggLenOk_19.2.2.2.1 aggShardOk_19_1).1 mk
  have ha20 := (checkAggShard_sound 1 (by omega) transfersW_20 aggWMC_20_1 aggWMCL_20_1 (by simpa [allTransfersShards] using trs_len_i 20 (by omega)) congOk_20 aggLenOk_20.2.2.1 aggLenOk_20.2.2.2.1 aggShardOk_20_1).1 mk
  have ha21 := (checkAggShard_sound 1 (by omega) transfersW_21 aggWMC_21_1 aggWMCL_21_1 (by simpa [allTransfersShards] using trs_len_i 21 (by omega)) congOk_21 aggLenOk_21.2.2.1 aggLenOk_21.2.2.2.1 aggShardOk_21_1).1 mk
  have ha22 := (checkAggShard_sound 1 (by omega) transfersW_22 aggWMC_22_1 aggWMCL_22_1 (by simpa [allTransfersShards] using trs_len_i 22 (by omega)) congOk_22 aggLenOk_22.2.2.1 aggLenOk_22.2.2.2.1 aggShardOk_22_1).1 mk
  have ha23 := (checkAggShard_sound 1 (by omega) transfersW_23 aggWMC_23_1 aggWMCL_23_1 (by simpa [allTransfersShards] using trs_len_i 23 (by omega)) congOk_23 aggLenOk_23.2.2.1 aggLenOk_23.2.2.2.1 aggShardOk_23_1).1 mk
  have ha24 := (checkAggShard_sound 1 (by omega) transfersW_24 aggWMC_24_1 aggWMCL_24_1 (by simpa [allTransfersShards] using trs_len_i 24 (by omega)) congOk_24 aggLenOk_24.2.2.1 aggLenOk_24.2.2.2.1 aggShardOk_24_1).1 mk
  have ha25 := (checkAggShard_sound 1 (by omega) transfersW_25 aggWMC_25_1 aggWMCL_25_1 (by simpa [allTransfersShards] using trs_len_i 25 (by omega)) congOk_25 aggLenOk_25.2.2.1 aggLenOk_25.2.2.2.1 aggShardOk_25_1).1 mk
  have ha26 := (checkAggShard_sound 1 (by omega) transfersW_26 aggWMC_26_1 aggWMCL_26_1 (by simpa [allTransfersShards] using trs_len_i 26 (by omega)) congOk_26 aggLenOk_26.2.2.1 aggLenOk_26.2.2.2.1 aggShardOk_26_1).1 mk
  have ha27 := (checkAggShard_sound 1 (by omega) transfersW_27 aggWMC_27_1 aggWMCL_27_1 (by simpa [allTransfersShards] using trs_len_i 27 (by omega)) congOk_27 aggLenOk_27.2.2.1 aggLenOk_27.2.2.2.1 aggShardOk_27_1).1 mk
  have ha28 := (checkAggShard_sound 1 (by omega) transfersW_28 aggWMC_28_1 aggWMCL_28_1 (by simpa [allTransfersShards] using trs_len_i 28 (by omega)) congOk_28 aggLenOk_28.2.2.1 aggLenOk_28.2.2.2.1 aggShardOk_28_1).1 mk
  have ha29 := (checkAggShard_sound 1 (by omega) transfersW_29 aggWMC_29_1 aggWMCL_29_1 (by simpa [allTransfersShards] using trs_len_i 29 (by omega)) congOk_29 aggLenOk_29.2.2.1 aggLenOk_29.2.2.2.1 aggShardOk_29_1).1 mk
  have ha30 := (checkAggShard_sound 1 (by omega) transfersW_30 aggWMC_30_1 aggWMCL_30_1 (by simpa [allTransfersShards] using trs_len_i 30 (by omega)) congOk_30 aggLenOk_30.2.2.1 aggLenOk_30.2.2.2.1 aggShardOk_30_1).1 mk
  have ha31 := (checkAggShard_sound 1 (by omega) transfersW_31 aggWMC_31_1 aggWMCL_31_1 (by simpa [allTransfersShards] using trs_len_i 31 (by omega)) congOk_31 aggLenOk_31.2.2.1 aggLenOk_31.2.2.2.1 aggShardOk_31_1).1 mk
  unfold allTransfersShards; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
  rw [hf, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, ha28, ha29, ha30, ha31]; omega

theorem mono_decomp_CL_1 (mk : Nat) :
    evalWM (unpackWMSparse mCLWMP1) mk = evalWM (unpackWMSparse spWMCL_P1) mk +
      (allTransfersShards.flatten.map fun tr => trSideEvalCL 1 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mk +
        trSideEvalCL 1 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mk).sum := by
  have hf := wm_eval_sum _ _ aggFinalOk_P1.2 finalLenOk_1.2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf
  have hm0 := wm_eval_sum _ _ midOk_0_1.2 midLenOk_0_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm0
  have hm1 := wm_eval_sum _ _ midOk_1_1.2 midLenOk_1_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm1
  have hm2 := wm_eval_sum _ _ midOk_2_1.2 midLenOk_2_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm2
  have hm3 := wm_eval_sum _ _ midOk_3_1.2 midLenOk_3_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm3
  have hm4 := wm_eval_sum _ _ midOk_4_1.2 midLenOk_4_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm4
  have hm5 := wm_eval_sum _ _ midOk_5_1.2 midLenOk_5_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm5
  have hm6 := wm_eval_sum _ _ midOk_6_1.2 midLenOk_6_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm6
  have hm7 := wm_eval_sum _ _ midOk_7_1.2 midLenOk_7_1.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm7
  have ha0 := (checkAggShard_sound 1 (by omega) transfersW_0 aggWMC_0_1 aggWMCL_0_1 (by simpa [allTransfersShards] using trs_len_i 0 (by omega)) congOk_0 aggLenOk_0.2.2.1 aggLenOk_0.2.2.2.1 aggShardOk_0_1).2 mk
  have ha1 := (checkAggShard_sound 1 (by omega) transfersW_1 aggWMC_1_1 aggWMCL_1_1 (by simpa [allTransfersShards] using trs_len_i 1 (by omega)) congOk_1 aggLenOk_1.2.2.1 aggLenOk_1.2.2.2.1 aggShardOk_1_1).2 mk
  have ha2 := (checkAggShard_sound 1 (by omega) transfersW_2 aggWMC_2_1 aggWMCL_2_1 (by simpa [allTransfersShards] using trs_len_i 2 (by omega)) congOk_2 aggLenOk_2.2.2.1 aggLenOk_2.2.2.2.1 aggShardOk_2_1).2 mk
  have ha3 := (checkAggShard_sound 1 (by omega) transfersW_3 aggWMC_3_1 aggWMCL_3_1 (by simpa [allTransfersShards] using trs_len_i 3 (by omega)) congOk_3 aggLenOk_3.2.2.1 aggLenOk_3.2.2.2.1 aggShardOk_3_1).2 mk
  have ha4 := (checkAggShard_sound 1 (by omega) transfersW_4 aggWMC_4_1 aggWMCL_4_1 (by simpa [allTransfersShards] using trs_len_i 4 (by omega)) congOk_4 aggLenOk_4.2.2.1 aggLenOk_4.2.2.2.1 aggShardOk_4_1).2 mk
  have ha5 := (checkAggShard_sound 1 (by omega) transfersW_5 aggWMC_5_1 aggWMCL_5_1 (by simpa [allTransfersShards] using trs_len_i 5 (by omega)) congOk_5 aggLenOk_5.2.2.1 aggLenOk_5.2.2.2.1 aggShardOk_5_1).2 mk
  have ha6 := (checkAggShard_sound 1 (by omega) transfersW_6 aggWMC_6_1 aggWMCL_6_1 (by simpa [allTransfersShards] using trs_len_i 6 (by omega)) congOk_6 aggLenOk_6.2.2.1 aggLenOk_6.2.2.2.1 aggShardOk_6_1).2 mk
  have ha7 := (checkAggShard_sound 1 (by omega) transfersW_7 aggWMC_7_1 aggWMCL_7_1 (by simpa [allTransfersShards] using trs_len_i 7 (by omega)) congOk_7 aggLenOk_7.2.2.1 aggLenOk_7.2.2.2.1 aggShardOk_7_1).2 mk
  have ha8 := (checkAggShard_sound 1 (by omega) transfersW_8 aggWMC_8_1 aggWMCL_8_1 (by simpa [allTransfersShards] using trs_len_i 8 (by omega)) congOk_8 aggLenOk_8.2.2.1 aggLenOk_8.2.2.2.1 aggShardOk_8_1).2 mk
  have ha9 := (checkAggShard_sound 1 (by omega) transfersW_9 aggWMC_9_1 aggWMCL_9_1 (by simpa [allTransfersShards] using trs_len_i 9 (by omega)) congOk_9 aggLenOk_9.2.2.1 aggLenOk_9.2.2.2.1 aggShardOk_9_1).2 mk
  have ha10 := (checkAggShard_sound 1 (by omega) transfersW_10 aggWMC_10_1 aggWMCL_10_1 (by simpa [allTransfersShards] using trs_len_i 10 (by omega)) congOk_10 aggLenOk_10.2.2.1 aggLenOk_10.2.2.2.1 aggShardOk_10_1).2 mk
  have ha11 := (checkAggShard_sound 1 (by omega) transfersW_11 aggWMC_11_1 aggWMCL_11_1 (by simpa [allTransfersShards] using trs_len_i 11 (by omega)) congOk_11 aggLenOk_11.2.2.1 aggLenOk_11.2.2.2.1 aggShardOk_11_1).2 mk
  have ha12 := (checkAggShard_sound 1 (by omega) transfersW_12 aggWMC_12_1 aggWMCL_12_1 (by simpa [allTransfersShards] using trs_len_i 12 (by omega)) congOk_12 aggLenOk_12.2.2.1 aggLenOk_12.2.2.2.1 aggShardOk_12_1).2 mk
  have ha13 := (checkAggShard_sound 1 (by omega) transfersW_13 aggWMC_13_1 aggWMCL_13_1 (by simpa [allTransfersShards] using trs_len_i 13 (by omega)) congOk_13 aggLenOk_13.2.2.1 aggLenOk_13.2.2.2.1 aggShardOk_13_1).2 mk
  have ha14 := (checkAggShard_sound 1 (by omega) transfersW_14 aggWMC_14_1 aggWMCL_14_1 (by simpa [allTransfersShards] using trs_len_i 14 (by omega)) congOk_14 aggLenOk_14.2.2.1 aggLenOk_14.2.2.2.1 aggShardOk_14_1).2 mk
  have ha15 := (checkAggShard_sound 1 (by omega) transfersW_15 aggWMC_15_1 aggWMCL_15_1 (by simpa [allTransfersShards] using trs_len_i 15 (by omega)) congOk_15 aggLenOk_15.2.2.1 aggLenOk_15.2.2.2.1 aggShardOk_15_1).2 mk
  have ha16 := (checkAggShard_sound 1 (by omega) transfersW_16 aggWMC_16_1 aggWMCL_16_1 (by simpa [allTransfersShards] using trs_len_i 16 (by omega)) congOk_16 aggLenOk_16.2.2.1 aggLenOk_16.2.2.2.1 aggShardOk_16_1).2 mk
  have ha17 := (checkAggShard_sound 1 (by omega) transfersW_17 aggWMC_17_1 aggWMCL_17_1 (by simpa [allTransfersShards] using trs_len_i 17 (by omega)) congOk_17 aggLenOk_17.2.2.1 aggLenOk_17.2.2.2.1 aggShardOk_17_1).2 mk
  have ha18 := (checkAggShard_sound 1 (by omega) transfersW_18 aggWMC_18_1 aggWMCL_18_1 (by simpa [allTransfersShards] using trs_len_i 18 (by omega)) congOk_18 aggLenOk_18.2.2.1 aggLenOk_18.2.2.2.1 aggShardOk_18_1).2 mk
  have ha19 := (checkAggShard_sound 1 (by omega) transfersW_19 aggWMC_19_1 aggWMCL_19_1 (by simpa [allTransfersShards] using trs_len_i 19 (by omega)) congOk_19 aggLenOk_19.2.2.1 aggLenOk_19.2.2.2.1 aggShardOk_19_1).2 mk
  have ha20 := (checkAggShard_sound 1 (by omega) transfersW_20 aggWMC_20_1 aggWMCL_20_1 (by simpa [allTransfersShards] using trs_len_i 20 (by omega)) congOk_20 aggLenOk_20.2.2.1 aggLenOk_20.2.2.2.1 aggShardOk_20_1).2 mk
  have ha21 := (checkAggShard_sound 1 (by omega) transfersW_21 aggWMC_21_1 aggWMCL_21_1 (by simpa [allTransfersShards] using trs_len_i 21 (by omega)) congOk_21 aggLenOk_21.2.2.1 aggLenOk_21.2.2.2.1 aggShardOk_21_1).2 mk
  have ha22 := (checkAggShard_sound 1 (by omega) transfersW_22 aggWMC_22_1 aggWMCL_22_1 (by simpa [allTransfersShards] using trs_len_i 22 (by omega)) congOk_22 aggLenOk_22.2.2.1 aggLenOk_22.2.2.2.1 aggShardOk_22_1).2 mk
  have ha23 := (checkAggShard_sound 1 (by omega) transfersW_23 aggWMC_23_1 aggWMCL_23_1 (by simpa [allTransfersShards] using trs_len_i 23 (by omega)) congOk_23 aggLenOk_23.2.2.1 aggLenOk_23.2.2.2.1 aggShardOk_23_1).2 mk
  have ha24 := (checkAggShard_sound 1 (by omega) transfersW_24 aggWMC_24_1 aggWMCL_24_1 (by simpa [allTransfersShards] using trs_len_i 24 (by omega)) congOk_24 aggLenOk_24.2.2.1 aggLenOk_24.2.2.2.1 aggShardOk_24_1).2 mk
  have ha25 := (checkAggShard_sound 1 (by omega) transfersW_25 aggWMC_25_1 aggWMCL_25_1 (by simpa [allTransfersShards] using trs_len_i 25 (by omega)) congOk_25 aggLenOk_25.2.2.1 aggLenOk_25.2.2.2.1 aggShardOk_25_1).2 mk
  have ha26 := (checkAggShard_sound 1 (by omega) transfersW_26 aggWMC_26_1 aggWMCL_26_1 (by simpa [allTransfersShards] using trs_len_i 26 (by omega)) congOk_26 aggLenOk_26.2.2.1 aggLenOk_26.2.2.2.1 aggShardOk_26_1).2 mk
  have ha27 := (checkAggShard_sound 1 (by omega) transfersW_27 aggWMC_27_1 aggWMCL_27_1 (by simpa [allTransfersShards] using trs_len_i 27 (by omega)) congOk_27 aggLenOk_27.2.2.1 aggLenOk_27.2.2.2.1 aggShardOk_27_1).2 mk
  have ha28 := (checkAggShard_sound 1 (by omega) transfersW_28 aggWMC_28_1 aggWMCL_28_1 (by simpa [allTransfersShards] using trs_len_i 28 (by omega)) congOk_28 aggLenOk_28.2.2.1 aggLenOk_28.2.2.2.1 aggShardOk_28_1).2 mk
  have ha29 := (checkAggShard_sound 1 (by omega) transfersW_29 aggWMC_29_1 aggWMCL_29_1 (by simpa [allTransfersShards] using trs_len_i 29 (by omega)) congOk_29 aggLenOk_29.2.2.1 aggLenOk_29.2.2.2.1 aggShardOk_29_1).2 mk
  have ha30 := (checkAggShard_sound 1 (by omega) transfersW_30 aggWMC_30_1 aggWMCL_30_1 (by simpa [allTransfersShards] using trs_len_i 30 (by omega)) congOk_30 aggLenOk_30.2.2.1 aggLenOk_30.2.2.2.1 aggShardOk_30_1).2 mk
  have ha31 := (checkAggShard_sound 1 (by omega) transfersW_31 aggWMC_31_1 aggWMCL_31_1 (by simpa [allTransfersShards] using trs_len_i 31 (by omega)) congOk_31 aggLenOk_31.2.2.1 aggLenOk_31.2.2.2.1 aggShardOk_31_1).2 mk
  unfold allTransfersShards; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
  rw [hf, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, ha28, ha29, ha30, ha31]; omega

theorem mono_decomp_C_2 (mk : Nat) :
    evalWM (unpackWMSparse mCWMP2) mk = evalWM (unpackWMSparse spWMC_P2) mk +
      (allTransfersShards.flatten.map fun tr => trSideEvalC 2 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mk +
        trSideEvalC 2 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mk).sum := by
  have hf := wm_eval_sum _ _ aggFinalOk_P2.1 finalLenOk_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf
  have hm0 := wm_eval_sum _ _ midOk_0_2.1 midLenOk_0_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm0
  have hm1 := wm_eval_sum _ _ midOk_1_2.1 midLenOk_1_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm1
  have hm2 := wm_eval_sum _ _ midOk_2_2.1 midLenOk_2_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm2
  have hm3 := wm_eval_sum _ _ midOk_3_2.1 midLenOk_3_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm3
  have hm4 := wm_eval_sum _ _ midOk_4_2.1 midLenOk_4_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm4
  have hm5 := wm_eval_sum _ _ midOk_5_2.1 midLenOk_5_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm5
  have hm6 := wm_eval_sum _ _ midOk_6_2.1 midLenOk_6_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm6
  have hm7 := wm_eval_sum _ _ midOk_7_2.1 midLenOk_7_2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm7
  have ha0 := (checkAggShard_sound 2 (by omega) transfersW_0 aggWMC_0_2 aggWMCL_0_2 (by simpa [allTransfersShards] using trs_len_i 0 (by omega)) congOk_0 aggLenOk_0.2.2.2.2.1 aggLenOk_0.2.2.2.2.2 aggShardOk_0_2).1 mk
  have ha1 := (checkAggShard_sound 2 (by omega) transfersW_1 aggWMC_1_2 aggWMCL_1_2 (by simpa [allTransfersShards] using trs_len_i 1 (by omega)) congOk_1 aggLenOk_1.2.2.2.2.1 aggLenOk_1.2.2.2.2.2 aggShardOk_1_2).1 mk
  have ha2 := (checkAggShard_sound 2 (by omega) transfersW_2 aggWMC_2_2 aggWMCL_2_2 (by simpa [allTransfersShards] using trs_len_i 2 (by omega)) congOk_2 aggLenOk_2.2.2.2.2.1 aggLenOk_2.2.2.2.2.2 aggShardOk_2_2).1 mk
  have ha3 := (checkAggShard_sound 2 (by omega) transfersW_3 aggWMC_3_2 aggWMCL_3_2 (by simpa [allTransfersShards] using trs_len_i 3 (by omega)) congOk_3 aggLenOk_3.2.2.2.2.1 aggLenOk_3.2.2.2.2.2 aggShardOk_3_2).1 mk
  have ha4 := (checkAggShard_sound 2 (by omega) transfersW_4 aggWMC_4_2 aggWMCL_4_2 (by simpa [allTransfersShards] using trs_len_i 4 (by omega)) congOk_4 aggLenOk_4.2.2.2.2.1 aggLenOk_4.2.2.2.2.2 aggShardOk_4_2).1 mk
  have ha5 := (checkAggShard_sound 2 (by omega) transfersW_5 aggWMC_5_2 aggWMCL_5_2 (by simpa [allTransfersShards] using trs_len_i 5 (by omega)) congOk_5 aggLenOk_5.2.2.2.2.1 aggLenOk_5.2.2.2.2.2 aggShardOk_5_2).1 mk
  have ha6 := (checkAggShard_sound 2 (by omega) transfersW_6 aggWMC_6_2 aggWMCL_6_2 (by simpa [allTransfersShards] using trs_len_i 6 (by omega)) congOk_6 aggLenOk_6.2.2.2.2.1 aggLenOk_6.2.2.2.2.2 aggShardOk_6_2).1 mk
  have ha7 := (checkAggShard_sound 2 (by omega) transfersW_7 aggWMC_7_2 aggWMCL_7_2 (by simpa [allTransfersShards] using trs_len_i 7 (by omega)) congOk_7 aggLenOk_7.2.2.2.2.1 aggLenOk_7.2.2.2.2.2 aggShardOk_7_2).1 mk
  have ha8 := (checkAggShard_sound 2 (by omega) transfersW_8 aggWMC_8_2 aggWMCL_8_2 (by simpa [allTransfersShards] using trs_len_i 8 (by omega)) congOk_8 aggLenOk_8.2.2.2.2.1 aggLenOk_8.2.2.2.2.2 aggShardOk_8_2).1 mk
  have ha9 := (checkAggShard_sound 2 (by omega) transfersW_9 aggWMC_9_2 aggWMCL_9_2 (by simpa [allTransfersShards] using trs_len_i 9 (by omega)) congOk_9 aggLenOk_9.2.2.2.2.1 aggLenOk_9.2.2.2.2.2 aggShardOk_9_2).1 mk
  have ha10 := (checkAggShard_sound 2 (by omega) transfersW_10 aggWMC_10_2 aggWMCL_10_2 (by simpa [allTransfersShards] using trs_len_i 10 (by omega)) congOk_10 aggLenOk_10.2.2.2.2.1 aggLenOk_10.2.2.2.2.2 aggShardOk_10_2).1 mk
  have ha11 := (checkAggShard_sound 2 (by omega) transfersW_11 aggWMC_11_2 aggWMCL_11_2 (by simpa [allTransfersShards] using trs_len_i 11 (by omega)) congOk_11 aggLenOk_11.2.2.2.2.1 aggLenOk_11.2.2.2.2.2 aggShardOk_11_2).1 mk
  have ha12 := (checkAggShard_sound 2 (by omega) transfersW_12 aggWMC_12_2 aggWMCL_12_2 (by simpa [allTransfersShards] using trs_len_i 12 (by omega)) congOk_12 aggLenOk_12.2.2.2.2.1 aggLenOk_12.2.2.2.2.2 aggShardOk_12_2).1 mk
  have ha13 := (checkAggShard_sound 2 (by omega) transfersW_13 aggWMC_13_2 aggWMCL_13_2 (by simpa [allTransfersShards] using trs_len_i 13 (by omega)) congOk_13 aggLenOk_13.2.2.2.2.1 aggLenOk_13.2.2.2.2.2 aggShardOk_13_2).1 mk
  have ha14 := (checkAggShard_sound 2 (by omega) transfersW_14 aggWMC_14_2 aggWMCL_14_2 (by simpa [allTransfersShards] using trs_len_i 14 (by omega)) congOk_14 aggLenOk_14.2.2.2.2.1 aggLenOk_14.2.2.2.2.2 aggShardOk_14_2).1 mk
  have ha15 := (checkAggShard_sound 2 (by omega) transfersW_15 aggWMC_15_2 aggWMCL_15_2 (by simpa [allTransfersShards] using trs_len_i 15 (by omega)) congOk_15 aggLenOk_15.2.2.2.2.1 aggLenOk_15.2.2.2.2.2 aggShardOk_15_2).1 mk
  have ha16 := (checkAggShard_sound 2 (by omega) transfersW_16 aggWMC_16_2 aggWMCL_16_2 (by simpa [allTransfersShards] using trs_len_i 16 (by omega)) congOk_16 aggLenOk_16.2.2.2.2.1 aggLenOk_16.2.2.2.2.2 aggShardOk_16_2).1 mk
  have ha17 := (checkAggShard_sound 2 (by omega) transfersW_17 aggWMC_17_2 aggWMCL_17_2 (by simpa [allTransfersShards] using trs_len_i 17 (by omega)) congOk_17 aggLenOk_17.2.2.2.2.1 aggLenOk_17.2.2.2.2.2 aggShardOk_17_2).1 mk
  have ha18 := (checkAggShard_sound 2 (by omega) transfersW_18 aggWMC_18_2 aggWMCL_18_2 (by simpa [allTransfersShards] using trs_len_i 18 (by omega)) congOk_18 aggLenOk_18.2.2.2.2.1 aggLenOk_18.2.2.2.2.2 aggShardOk_18_2).1 mk
  have ha19 := (checkAggShard_sound 2 (by omega) transfersW_19 aggWMC_19_2 aggWMCL_19_2 (by simpa [allTransfersShards] using trs_len_i 19 (by omega)) congOk_19 aggLenOk_19.2.2.2.2.1 aggLenOk_19.2.2.2.2.2 aggShardOk_19_2).1 mk
  have ha20 := (checkAggShard_sound 2 (by omega) transfersW_20 aggWMC_20_2 aggWMCL_20_2 (by simpa [allTransfersShards] using trs_len_i 20 (by omega)) congOk_20 aggLenOk_20.2.2.2.2.1 aggLenOk_20.2.2.2.2.2 aggShardOk_20_2).1 mk
  have ha21 := (checkAggShard_sound 2 (by omega) transfersW_21 aggWMC_21_2 aggWMCL_21_2 (by simpa [allTransfersShards] using trs_len_i 21 (by omega)) congOk_21 aggLenOk_21.2.2.2.2.1 aggLenOk_21.2.2.2.2.2 aggShardOk_21_2).1 mk
  have ha22 := (checkAggShard_sound 2 (by omega) transfersW_22 aggWMC_22_2 aggWMCL_22_2 (by simpa [allTransfersShards] using trs_len_i 22 (by omega)) congOk_22 aggLenOk_22.2.2.2.2.1 aggLenOk_22.2.2.2.2.2 aggShardOk_22_2).1 mk
  have ha23 := (checkAggShard_sound 2 (by omega) transfersW_23 aggWMC_23_2 aggWMCL_23_2 (by simpa [allTransfersShards] using trs_len_i 23 (by omega)) congOk_23 aggLenOk_23.2.2.2.2.1 aggLenOk_23.2.2.2.2.2 aggShardOk_23_2).1 mk
  have ha24 := (checkAggShard_sound 2 (by omega) transfersW_24 aggWMC_24_2 aggWMCL_24_2 (by simpa [allTransfersShards] using trs_len_i 24 (by omega)) congOk_24 aggLenOk_24.2.2.2.2.1 aggLenOk_24.2.2.2.2.2 aggShardOk_24_2).1 mk
  have ha25 := (checkAggShard_sound 2 (by omega) transfersW_25 aggWMC_25_2 aggWMCL_25_2 (by simpa [allTransfersShards] using trs_len_i 25 (by omega)) congOk_25 aggLenOk_25.2.2.2.2.1 aggLenOk_25.2.2.2.2.2 aggShardOk_25_2).1 mk
  have ha26 := (checkAggShard_sound 2 (by omega) transfersW_26 aggWMC_26_2 aggWMCL_26_2 (by simpa [allTransfersShards] using trs_len_i 26 (by omega)) congOk_26 aggLenOk_26.2.2.2.2.1 aggLenOk_26.2.2.2.2.2 aggShardOk_26_2).1 mk
  have ha27 := (checkAggShard_sound 2 (by omega) transfersW_27 aggWMC_27_2 aggWMCL_27_2 (by simpa [allTransfersShards] using trs_len_i 27 (by omega)) congOk_27 aggLenOk_27.2.2.2.2.1 aggLenOk_27.2.2.2.2.2 aggShardOk_27_2).1 mk
  have ha28 := (checkAggShard_sound 2 (by omega) transfersW_28 aggWMC_28_2 aggWMCL_28_2 (by simpa [allTransfersShards] using trs_len_i 28 (by omega)) congOk_28 aggLenOk_28.2.2.2.2.1 aggLenOk_28.2.2.2.2.2 aggShardOk_28_2).1 mk
  have ha29 := (checkAggShard_sound 2 (by omega) transfersW_29 aggWMC_29_2 aggWMCL_29_2 (by simpa [allTransfersShards] using trs_len_i 29 (by omega)) congOk_29 aggLenOk_29.2.2.2.2.1 aggLenOk_29.2.2.2.2.2 aggShardOk_29_2).1 mk
  have ha30 := (checkAggShard_sound 2 (by omega) transfersW_30 aggWMC_30_2 aggWMCL_30_2 (by simpa [allTransfersShards] using trs_len_i 30 (by omega)) congOk_30 aggLenOk_30.2.2.2.2.1 aggLenOk_30.2.2.2.2.2 aggShardOk_30_2).1 mk
  have ha31 := (checkAggShard_sound 2 (by omega) transfersW_31 aggWMC_31_2 aggWMCL_31_2 (by simpa [allTransfersShards] using trs_len_i 31 (by omega)) congOk_31 aggLenOk_31.2.2.2.2.1 aggLenOk_31.2.2.2.2.2 aggShardOk_31_2).1 mk
  unfold allTransfersShards; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
  rw [hf, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, ha28, ha29, ha30, ha31]; omega

theorem mono_decomp_CL_2 (mk : Nat) :
    evalWM (unpackWMSparse mCLWMP2) mk = evalWM (unpackWMSparse spWMCL_P2) mk +
      (allTransfersShards.flatten.map fun tr => trSideEvalCL 2 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mk +
        trSideEvalCL 2 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mk).sum := by
  have hf := wm_eval_sum _ _ aggFinalOk_P2.2 finalLenOk_2.2.1 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hf
  have hm0 := wm_eval_sum _ _ midOk_0_2.2 midLenOk_0_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm0
  have hm1 := wm_eval_sum _ _ midOk_1_2.2 midLenOk_1_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm1
  have hm2 := wm_eval_sum _ _ midOk_2_2.2 midLenOk_2_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm2
  have hm3 := wm_eval_sum _ _ midOk_3_2.2 midLenOk_3_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm3
  have hm4 := wm_eval_sum _ _ midOk_4_2.2 midLenOk_4_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm4
  have hm5 := wm_eval_sum _ _ midOk_5_2.2 midLenOk_5_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm5
  have hm6 := wm_eval_sum _ _ midOk_6_2.2 midLenOk_6_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm6
  have hm7 := wm_eval_sum _ _ midOk_7_2.2 midLenOk_7_2.2 mk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm7
  have ha0 := (checkAggShard_sound 2 (by omega) transfersW_0 aggWMC_0_2 aggWMCL_0_2 (by simpa [allTransfersShards] using trs_len_i 0 (by omega)) congOk_0 aggLenOk_0.2.2.2.2.1 aggLenOk_0.2.2.2.2.2 aggShardOk_0_2).2 mk
  have ha1 := (checkAggShard_sound 2 (by omega) transfersW_1 aggWMC_1_2 aggWMCL_1_2 (by simpa [allTransfersShards] using trs_len_i 1 (by omega)) congOk_1 aggLenOk_1.2.2.2.2.1 aggLenOk_1.2.2.2.2.2 aggShardOk_1_2).2 mk
  have ha2 := (checkAggShard_sound 2 (by omega) transfersW_2 aggWMC_2_2 aggWMCL_2_2 (by simpa [allTransfersShards] using trs_len_i 2 (by omega)) congOk_2 aggLenOk_2.2.2.2.2.1 aggLenOk_2.2.2.2.2.2 aggShardOk_2_2).2 mk
  have ha3 := (checkAggShard_sound 2 (by omega) transfersW_3 aggWMC_3_2 aggWMCL_3_2 (by simpa [allTransfersShards] using trs_len_i 3 (by omega)) congOk_3 aggLenOk_3.2.2.2.2.1 aggLenOk_3.2.2.2.2.2 aggShardOk_3_2).2 mk
  have ha4 := (checkAggShard_sound 2 (by omega) transfersW_4 aggWMC_4_2 aggWMCL_4_2 (by simpa [allTransfersShards] using trs_len_i 4 (by omega)) congOk_4 aggLenOk_4.2.2.2.2.1 aggLenOk_4.2.2.2.2.2 aggShardOk_4_2).2 mk
  have ha5 := (checkAggShard_sound 2 (by omega) transfersW_5 aggWMC_5_2 aggWMCL_5_2 (by simpa [allTransfersShards] using trs_len_i 5 (by omega)) congOk_5 aggLenOk_5.2.2.2.2.1 aggLenOk_5.2.2.2.2.2 aggShardOk_5_2).2 mk
  have ha6 := (checkAggShard_sound 2 (by omega) transfersW_6 aggWMC_6_2 aggWMCL_6_2 (by simpa [allTransfersShards] using trs_len_i 6 (by omega)) congOk_6 aggLenOk_6.2.2.2.2.1 aggLenOk_6.2.2.2.2.2 aggShardOk_6_2).2 mk
  have ha7 := (checkAggShard_sound 2 (by omega) transfersW_7 aggWMC_7_2 aggWMCL_7_2 (by simpa [allTransfersShards] using trs_len_i 7 (by omega)) congOk_7 aggLenOk_7.2.2.2.2.1 aggLenOk_7.2.2.2.2.2 aggShardOk_7_2).2 mk
  have ha8 := (checkAggShard_sound 2 (by omega) transfersW_8 aggWMC_8_2 aggWMCL_8_2 (by simpa [allTransfersShards] using trs_len_i 8 (by omega)) congOk_8 aggLenOk_8.2.2.2.2.1 aggLenOk_8.2.2.2.2.2 aggShardOk_8_2).2 mk
  have ha9 := (checkAggShard_sound 2 (by omega) transfersW_9 aggWMC_9_2 aggWMCL_9_2 (by simpa [allTransfersShards] using trs_len_i 9 (by omega)) congOk_9 aggLenOk_9.2.2.2.2.1 aggLenOk_9.2.2.2.2.2 aggShardOk_9_2).2 mk
  have ha10 := (checkAggShard_sound 2 (by omega) transfersW_10 aggWMC_10_2 aggWMCL_10_2 (by simpa [allTransfersShards] using trs_len_i 10 (by omega)) congOk_10 aggLenOk_10.2.2.2.2.1 aggLenOk_10.2.2.2.2.2 aggShardOk_10_2).2 mk
  have ha11 := (checkAggShard_sound 2 (by omega) transfersW_11 aggWMC_11_2 aggWMCL_11_2 (by simpa [allTransfersShards] using trs_len_i 11 (by omega)) congOk_11 aggLenOk_11.2.2.2.2.1 aggLenOk_11.2.2.2.2.2 aggShardOk_11_2).2 mk
  have ha12 := (checkAggShard_sound 2 (by omega) transfersW_12 aggWMC_12_2 aggWMCL_12_2 (by simpa [allTransfersShards] using trs_len_i 12 (by omega)) congOk_12 aggLenOk_12.2.2.2.2.1 aggLenOk_12.2.2.2.2.2 aggShardOk_12_2).2 mk
  have ha13 := (checkAggShard_sound 2 (by omega) transfersW_13 aggWMC_13_2 aggWMCL_13_2 (by simpa [allTransfersShards] using trs_len_i 13 (by omega)) congOk_13 aggLenOk_13.2.2.2.2.1 aggLenOk_13.2.2.2.2.2 aggShardOk_13_2).2 mk
  have ha14 := (checkAggShard_sound 2 (by omega) transfersW_14 aggWMC_14_2 aggWMCL_14_2 (by simpa [allTransfersShards] using trs_len_i 14 (by omega)) congOk_14 aggLenOk_14.2.2.2.2.1 aggLenOk_14.2.2.2.2.2 aggShardOk_14_2).2 mk
  have ha15 := (checkAggShard_sound 2 (by omega) transfersW_15 aggWMC_15_2 aggWMCL_15_2 (by simpa [allTransfersShards] using trs_len_i 15 (by omega)) congOk_15 aggLenOk_15.2.2.2.2.1 aggLenOk_15.2.2.2.2.2 aggShardOk_15_2).2 mk
  have ha16 := (checkAggShard_sound 2 (by omega) transfersW_16 aggWMC_16_2 aggWMCL_16_2 (by simpa [allTransfersShards] using trs_len_i 16 (by omega)) congOk_16 aggLenOk_16.2.2.2.2.1 aggLenOk_16.2.2.2.2.2 aggShardOk_16_2).2 mk
  have ha17 := (checkAggShard_sound 2 (by omega) transfersW_17 aggWMC_17_2 aggWMCL_17_2 (by simpa [allTransfersShards] using trs_len_i 17 (by omega)) congOk_17 aggLenOk_17.2.2.2.2.1 aggLenOk_17.2.2.2.2.2 aggShardOk_17_2).2 mk
  have ha18 := (checkAggShard_sound 2 (by omega) transfersW_18 aggWMC_18_2 aggWMCL_18_2 (by simpa [allTransfersShards] using trs_len_i 18 (by omega)) congOk_18 aggLenOk_18.2.2.2.2.1 aggLenOk_18.2.2.2.2.2 aggShardOk_18_2).2 mk
  have ha19 := (checkAggShard_sound 2 (by omega) transfersW_19 aggWMC_19_2 aggWMCL_19_2 (by simpa [allTransfersShards] using trs_len_i 19 (by omega)) congOk_19 aggLenOk_19.2.2.2.2.1 aggLenOk_19.2.2.2.2.2 aggShardOk_19_2).2 mk
  have ha20 := (checkAggShard_sound 2 (by omega) transfersW_20 aggWMC_20_2 aggWMCL_20_2 (by simpa [allTransfersShards] using trs_len_i 20 (by omega)) congOk_20 aggLenOk_20.2.2.2.2.1 aggLenOk_20.2.2.2.2.2 aggShardOk_20_2).2 mk
  have ha21 := (checkAggShard_sound 2 (by omega) transfersW_21 aggWMC_21_2 aggWMCL_21_2 (by simpa [allTransfersShards] using trs_len_i 21 (by omega)) congOk_21 aggLenOk_21.2.2.2.2.1 aggLenOk_21.2.2.2.2.2 aggShardOk_21_2).2 mk
  have ha22 := (checkAggShard_sound 2 (by omega) transfersW_22 aggWMC_22_2 aggWMCL_22_2 (by simpa [allTransfersShards] using trs_len_i 22 (by omega)) congOk_22 aggLenOk_22.2.2.2.2.1 aggLenOk_22.2.2.2.2.2 aggShardOk_22_2).2 mk
  have ha23 := (checkAggShard_sound 2 (by omega) transfersW_23 aggWMC_23_2 aggWMCL_23_2 (by simpa [allTransfersShards] using trs_len_i 23 (by omega)) congOk_23 aggLenOk_23.2.2.2.2.1 aggLenOk_23.2.2.2.2.2 aggShardOk_23_2).2 mk
  have ha24 := (checkAggShard_sound 2 (by omega) transfersW_24 aggWMC_24_2 aggWMCL_24_2 (by simpa [allTransfersShards] using trs_len_i 24 (by omega)) congOk_24 aggLenOk_24.2.2.2.2.1 aggLenOk_24.2.2.2.2.2 aggShardOk_24_2).2 mk
  have ha25 := (checkAggShard_sound 2 (by omega) transfersW_25 aggWMC_25_2 aggWMCL_25_2 (by simpa [allTransfersShards] using trs_len_i 25 (by omega)) congOk_25 aggLenOk_25.2.2.2.2.1 aggLenOk_25.2.2.2.2.2 aggShardOk_25_2).2 mk
  have ha26 := (checkAggShard_sound 2 (by omega) transfersW_26 aggWMC_26_2 aggWMCL_26_2 (by simpa [allTransfersShards] using trs_len_i 26 (by omega)) congOk_26 aggLenOk_26.2.2.2.2.1 aggLenOk_26.2.2.2.2.2 aggShardOk_26_2).2 mk
  have ha27 := (checkAggShard_sound 2 (by omega) transfersW_27 aggWMC_27_2 aggWMCL_27_2 (by simpa [allTransfersShards] using trs_len_i 27 (by omega)) congOk_27 aggLenOk_27.2.2.2.2.1 aggLenOk_27.2.2.2.2.2 aggShardOk_27_2).2 mk
  have ha28 := (checkAggShard_sound 2 (by omega) transfersW_28 aggWMC_28_2 aggWMCL_28_2 (by simpa [allTransfersShards] using trs_len_i 28 (by omega)) congOk_28 aggLenOk_28.2.2.2.2.1 aggLenOk_28.2.2.2.2.2 aggShardOk_28_2).2 mk
  have ha29 := (checkAggShard_sound 2 (by omega) transfersW_29 aggWMC_29_2 aggWMCL_29_2 (by simpa [allTransfersShards] using trs_len_i 29 (by omega)) congOk_29 aggLenOk_29.2.2.2.2.1 aggLenOk_29.2.2.2.2.2 aggShardOk_29_2).2 mk
  have ha30 := (checkAggShard_sound 2 (by omega) transfersW_30 aggWMC_30_2 aggWMCL_30_2 (by simpa [allTransfersShards] using trs_len_i 30 (by omega)) congOk_30 aggLenOk_30.2.2.2.2.1 aggLenOk_30.2.2.2.2.2 aggShardOk_30_2).2 mk
  have ha31 := (checkAggShard_sound 2 (by omega) transfersW_31 aggWMC_31_2 aggWMCL_31_2 (by simpa [allTransfersShards] using trs_len_i 31 (by omega)) congOk_31 aggLenOk_31.2.2.2.2.1 aggLenOk_31.2.2.2.2.2 aggShardOk_31_2).2 mk
  unfold allTransfersShards; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
  rw [hf, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, ha28, ha29, ha30, ha31]; omega

private theorem capP0_eq_shard (mc : Nat) (hmc : mc < 16384) :
    capP0 mc = match mc >>> 9 with
      | 0 => capP0_0 (mc &&& 1023)
      | 1 => capP0_0 (mc &&& 1023)
      | 2 => capP0_1 (mc &&& 1023)
      | 3 => capP0_1 (mc &&& 1023)
      | 4 => capP0_2 (mc &&& 1023)
      | 5 => capP0_2 (mc &&& 1023)
      | 6 => capP0_3 (mc &&& 1023)
      | 7 => capP0_3 (mc &&& 1023)
      | 8 => capP0_4 (mc &&& 1023)
      | 9 => capP0_4 (mc &&& 1023)
      | 10 => capP0_5 (mc &&& 1023)
      | 11 => capP0_5 (mc &&& 1023)
      | 12 => capP0_6 (mc &&& 1023)
      | 13 => capP0_6 (mc &&& 1023)
      | 14 => capP0_7 (mc &&& 1023)
      | 15 => capP0_7 (mc &&& 1023)
      | 16 => capP0_8 (mc &&& 1023)
      | 17 => capP0_8 (mc &&& 1023)
      | 18 => capP0_9 (mc &&& 1023)
      | 19 => capP0_9 (mc &&& 1023)
      | 20 => capP0_10 (mc &&& 1023)
      | 21 => capP0_10 (mc &&& 1023)
      | 22 => capP0_11 (mc &&& 1023)
      | 23 => capP0_11 (mc &&& 1023)
      | 24 => capP0_12 (mc &&& 1023)
      | 25 => capP0_12 (mc &&& 1023)
      | 26 => capP0_13 (mc &&& 1023)
      | 27 => capP0_13 (mc &&& 1023)
      | 28 => capP0_14 (mc &&& 1023)
      | 29 => capP0_14 (mc &&& 1023)
      | 30 => capP0_15 (mc &&& 1023)
      | 31 => capP0_15 (mc &&& 1023)
      | _ => (0, 0) := by
  have hq : mc >>> 9 < 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hq2 : mc >>> 10 = (mc >>> 9) / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (2 ^ 10 : Nat) = 2 ^ 9 * 2 by decide, ← Nat.div_div_eq_div_mul]
  unfold capP0; dsimp only; rw [hq2]
  match h : mc >>> 9, hq with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | n + 32, hlt => omega

theorem probe_score_le_0 {S' : Set (ℝ × ℝ)} (hfree : AvoidsUnitTri2 S') (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    let mc := mcOf S' 0 t θ refl; let ml := mlOf S' 0 t θ refl; let mr := mrOf S' 0 t θ refl
    evalWM (unpackWMSparse mCWMP0) mc +
    evalWM (unpackWMSparse mCLWMP0) ((mc <<< 12) ||| ml) +
    evalWM (unpackWMSparse mCLWMP0) ((symMcOf symCP0 mc <<< 12) ||| mr) ≤ 17302638979 := by
  obtain ⟨hnc, hns, hc2L, hc1L, hl3L, hc2R, hc1R, hl3R, hlr, hlr_b⟩ := probe_tri_free hfree (p := 0) (by omega) probeGeomP0Ok t θ refl
  have hmc_lt : mcOf S' 0 t θ refl < 16384 := by simpa [mcOf, mcPts, probeNC] using maskOfPts_lt S' (mcPts 0) t θ refl
  have hsmc_lt : symMcOf symCP0 (mcOf S' 0 t θ refl) < 16384 := by
    change symMcOf symCP0 (mcOf S' 0 t θ refl) < 2 ^ 14
    apply lt_two_pow_of_testBit; intro k hk
    obtain ⟨_, _, hsym, _⟩ := probe_sym_lOrd_ok 0 (by omega)
    have hsym' : ∀ i < 14, symCP0.getD i 0 < 14 ∧ symCP0.getD (symCP0.getD i 0) 0 = i := hsym
    rw [testBit_symMcOf (nC := 14) (by decide) hsym' hmc_lt, ite_eq_right (by omega)]
  have hml_lt : mlOf S' 0 t θ refl < 2 ^ 12 := by simpa [mlOf, mlPts, probeLOrder, lOrderP0] using maskOfPts_lt S' (mlPts 0) t θ refl
  have hmr_lt : mrOf S' 0 t θ refl < 2 ^ 12 := by simpa [mrOf, mrPts, probeLOrder, lOrderP0] using maskOfPts_lt S' (mrPts 0) t θ refl
  have hpw := isStrictlyAsc_sound _ finalLenOk_0.2.2.2
  have hsw : ∀ c l, c < 16384 → l < 2 ^ 12 → noTri trisCP0 c = true →
      (∀ q ∈ c2l1P0, (q.1 &&& c) == q.1 → (q.2 &&& l) != q.2) →
      (∀ q ∈ c1l2P0, (q.1 &&& c) == q.1 → (q.2 &&& l) != q.2) →
      (∀ lm ∈ l3P0, (lm &&& l) != lm) →
      evalWM (unpackWMSparse mCLWMP0) ((c <<< 12) ||| l) ≤ (laneGet (capP0 c).2 (l % 2 ^ (capP0 c).1) : Int) - (capBiasVal : Int) := by
    intro c l hc hl hnt h1 h2 h3
    have hq : c >>> 9 < 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [capP0_eq_shard c hc]
    match h : c >>> 9, hq with
    | 0, _ => exact (checkSwarShard12_sound 9 0 0 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_0 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_0 c l h hl hnt h1 h2 h3).2
    | 1, _ => exact (checkSwarShard12_sound 9 0 1 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_0 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_1 c l h hl hnt h1 h2 h3).2
    | 2, _ => exact (checkSwarShard12_sound 9 0 2 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_1 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_2 c l h hl hnt h1 h2 h3).2
    | 3, _ => exact (checkSwarShard12_sound 9 0 3 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_1 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_3 c l h hl hnt h1 h2 h3).2
    | 4, _ => exact (checkSwarShard12_sound 9 0 4 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_2 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_4 c l h hl hnt h1 h2 h3).2
    | 5, _ => exact (checkSwarShard12_sound 9 0 5 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_2 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_5 c l h hl hnt h1 h2 h3).2
    | 6, _ => exact (checkSwarShard12_sound 9 0 6 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_3 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_6 c l h hl hnt h1 h2 h3).2
    | 7, _ => exact (checkSwarShard12_sound 9 0 7 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_3 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_7 c l h hl hnt h1 h2 h3).2
    | 8, _ => exact (checkSwarShard12_sound 9 0 8 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_4 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_8 c l h hl hnt h1 h2 h3).2
    | 9, _ => exact (checkSwarShard12_sound 9 0 9 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_4 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_9 c l h hl hnt h1 h2 h3).2
    | 10, _ => exact (checkSwarShard12_sound 9 0 10 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_5 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_10 c l h hl hnt h1 h2 h3).2
    | 11, _ => exact (checkSwarShard12_sound 9 0 11 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_5 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_11 c l h hl hnt h1 h2 h3).2
    | 12, _ => exact (checkSwarShard12_sound 9 0 12 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_6 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_12 c l h hl hnt h1 h2 h3).2
    | 13, _ => exact (checkSwarShard12_sound 9 0 13 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_6 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_13 c l h hl hnt h1 h2 h3).2
    | 14, _ => exact (checkSwarShard12_sound 9 0 14 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_7 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_14 c l h hl hnt h1 h2 h3).2
    | 15, _ => exact (checkSwarShard12_sound 9 0 15 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_7 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_15 c l h hl hnt h1 h2 h3).2
    | 16, _ => exact (checkSwarShard12_sound 9 0 16 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_8 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_16 c l h hl hnt h1 h2 h3).2
    | 17, _ => exact (checkSwarShard12_sound 9 0 17 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_8 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_17 c l h hl hnt h1 h2 h3).2
    | 18, _ => exact (checkSwarShard12_sound 9 0 18 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_9 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_18 c l h hl hnt h1 h2 h3).2
    | 19, _ => exact (checkSwarShard12_sound 9 0 19 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_9 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_19 c l h hl hnt h1 h2 h3).2
    | 20, _ => exact (checkSwarShard12_sound 9 0 20 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_10 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_20 c l h hl hnt h1 h2 h3).2
    | 21, _ => exact (checkSwarShard12_sound 9 0 21 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_10 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_21 c l h hl hnt h1 h2 h3).2
    | 22, _ => exact (checkSwarShard12_sound 9 0 22 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_11 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_22 c l h hl hnt h1 h2 h3).2
    | 23, _ => exact (checkSwarShard12_sound 9 0 23 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_11 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_23 c l h hl hnt h1 h2 h3).2
    | 24, _ => exact (checkSwarShard12_sound 9 0 24 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_12 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_24 c l h hl hnt h1 h2 h3).2
    | 25, _ => exact (checkSwarShard12_sound 9 0 25 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_12 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_25 c l h hl hnt h1 h2 h3).2
    | 26, _ => exact (checkSwarShard12_sound 9 0 26 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_13 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_26 c l h hl hnt h1 h2 h3).2
    | 27, _ => exact (checkSwarShard12_sound 9 0 27 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_13 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_27 c l h hl hnt h1 h2 h3).2
    | 28, _ => exact (checkSwarShard12_sound 9 0 28 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_14 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_28 c l h hl hnt h1 h2 h3).2
    | 29, _ => exact (checkSwarShard12_sound 9 0 29 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_14 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_29 c l h hl hnt h1 h2 h3).2
    | 30, _ => exact (checkSwarShard12_sound 9 0 30 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_15 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_30 c l h hl hnt h1 h2 h3).2
    | 31, _ => exact (checkSwarShard12_sound 9 0 31 9 (by omega) trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_15 (mc &&& 1023)) hpw finalLenOk_0.2.2.1 swarOk_P0_31 c l h hl hnt h1 h2 h3).2
    | n + 32, hlt => omega
  have hL := hsw _ _ hmc_lt hml_lt hnc hc2L hc1L hl3L
  have hR := hsw _ _ hsmc_lt hmr_lt hns hc2R hc1R hl3R
  have hB : evalWM (unpackWMSparse mCWMP0) (mcOf S' 0 t θ refl) +
      ((laneGet (capP0 (mcOf S' 0 t θ refl)).2 (mlOf S' 0 t θ refl % 2 ^ (capP0 (mcOf S' 0 t θ refl)).1) : Int) - (capBiasVal : Int)) +
      ((laneGet (capP0 (symMcOf symCP0 (mcOf S' 0 t θ refl))).2 (mrOf S' 0 t θ refl % 2 ^ (capP0 (symMcOf symCP0 (mcOf S' 0 t θ refl))).1) : Int) - (capBiasVal : Int)) ≤ 17302638979 := by
    have hq : mcOf S' 0 t θ refl / 512 < 32 := by omega
    match h : mcOf S' 0 t θ refl / 512, hq with
    | 0, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 0 512 hlr_b bridgeOk_P0_0 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 1, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 512 512 hlr_b bridgeOk_P0_1 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 2, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 1024 512 hlr_b bridgeOk_P0_2 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 3, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 1536 512 hlr_b bridgeOk_P0_3 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 4, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 2048 512 hlr_b bridgeOk_P0_4 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 5, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 2560 512 hlr_b bridgeOk_P0_5 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 6, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 3072 512 hlr_b bridgeOk_P0_6 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 7, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 3584 512 hlr_b bridgeOk_P0_7 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 8, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 4096 512 hlr_b bridgeOk_P0_8 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 9, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 4608 512 hlr_b bridgeOk_P0_9 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 10, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 5120 512 hlr_b bridgeOk_P0_10 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 11, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 5632 512 hlr_b bridgeOk_P0_11 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 12, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 6144 512 hlr_b bridgeOk_P0_12 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 13, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 6656 512 hlr_b bridgeOk_P0_13 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 14, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 7168 512 hlr_b bridgeOk_P0_14 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 15, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 7680 512 hlr_b bridgeOk_P0_15 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 16, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 8192 512 hlr_b bridgeOk_P0_16 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 17, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 8704 512 hlr_b bridgeOk_P0_17 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 18, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 9216 512 hlr_b bridgeOk_P0_18 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 19, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 9728 512 hlr_b bridgeOk_P0_19 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 20, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 10240 512 hlr_b bridgeOk_P0_20 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 21, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 10752 512 hlr_b bridgeOk_P0_21 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 22, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 11264 512 hlr_b bridgeOk_P0_22 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 23, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 11776 512 hlr_b bridgeOk_P0_23 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 24, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 12288 512 hlr_b bridgeOk_P0_24 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 25, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 12800 512 hlr_b bridgeOk_P0_25 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 26, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 13312 512 hlr_b bridgeOk_P0_26 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 27, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 13824 512 hlr_b bridgeOk_P0_27 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 28, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 14336 512 hlr_b bridgeOk_P0_28 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 29, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 14848 512 hlr_b bridgeOk_P0_29 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 30, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 15360 512 hlr_b bridgeOk_P0_30 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 31, _ => exact (checkBridgeShard_sound 9 trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 15872 512 hlr_b bridgeOk_P0_31 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | n + 32, hlt => omega
  omega

theorem probe_score_le_1 {S' : Set (ℝ × ℝ)} (hfree : AvoidsUnitTri2 S') (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    let mc := mcOf S' 1 t θ refl; let ml := mlOf S' 1 t θ refl; let mr := mrOf S' 1 t θ refl
    evalWM (unpackWMSparse mCWMP1) mc +
    evalWM (unpackWMSparse mCLWMP1) ((mc <<< 15) ||| ml) +
    evalWM (unpackWMSparse mCLWMP1) ((symMcOf symCP1 mc <<< 15) ||| mr) ≤ 17236176413 := by
  obtain ⟨hnc, hns, hc2L, hc1L, hl3L, hc2R, hc1R, hl3R, hlr, hlr_b⟩ := probe_tri_free hfree (p := 1) (by omega) probeGeomP1Ok t θ refl
  have hmc_lt : mcOf S' 1 t θ refl < 1024 := by simpa [mcOf, mcPts, probeNC] using maskOfPts_lt S' (mcPts 1) t θ refl
  have hsmc_lt : symMcOf symCP1 (mcOf S' 1 t θ refl) < 1024 := by
    change symMcOf symCP1 (mcOf S' 1 t θ refl) < 2 ^ 10
    apply lt_two_pow_of_testBit; intro k hk
    obtain ⟨_, _, hsym, _⟩ := probe_sym_lOrd_ok 1 (by omega)
    have hsym' : ∀ i < 10, symCP1.getD i 0 < 10 ∧ symCP1.getD (symCP1.getD i 0) 0 = i := hsym
    rw [testBit_symMcOf (nC := 10) (by decide) hsym' hmc_lt, ite_eq_right (by omega)]
  have hml_lt : mlOf S' 1 t θ refl < 2 ^ 15 := by simpa [mlOf, mlPts, probeLOrder, lOrderP1] using maskOfPts_lt S' (mlPts 1) t θ refl
  have hmr_lt : mrOf S' 1 t θ refl < 2 ^ 15 := by simpa [mrOf, mrPts, probeLOrder, lOrderP1] using maskOfPts_lt S' (mrPts 1) t θ refl
  have hpw := isStrictlyAsc_sound _ finalLenOk_1.2.2.2
  have hsw : ∀ c l, c < 1024 → l < 2 ^ 15 → noTri trisCP1 c = true →
      (∀ q ∈ c2l1P1, (q.1 &&& c) == q.1 → (q.2 &&& l) != q.2) →
      (∀ q ∈ c1l2P1, (q.1 &&& c) == q.1 → (q.2 &&& l) != q.2) →
      (∀ lm ∈ l3P1, (lm &&& l) != lm) →
      evalWM (unpackWMSparse mCLWMP1) ((c <<< 15) ||| l) ≤ (laneGet (capP1 c).2 (l % 2 ^ (capP1 c).1) : Int) - (capBiasVal : Int) := by
    intro c l hc hl hnt h1 h2 h3
    have hq : c >>> 6 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
    match h : c >>> 6, hq with
    | 0, _ => exact (checkSwarShard12_sound 6 3 0 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_0 c l h hl hnt h1 h2 h3).2
    | 1, _ => exact (checkSwarShard12_sound 6 3 1 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_1 c l h hl hnt h1 h2 h3).2
    | 2, _ => exact (checkSwarShard12_sound 6 3 2 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_2 c l h hl hnt h1 h2 h3).2
    | 3, _ => exact (checkSwarShard12_sound 6 3 3 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_3 c l h hl hnt h1 h2 h3).2
    | 4, _ => exact (checkSwarShard12_sound 6 3 4 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_4 c l h hl hnt h1 h2 h3).2
    | 5, _ => exact (checkSwarShard12_sound 6 3 5 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_5 c l h hl hnt h1 h2 h3).2
    | 6, _ => exact (checkSwarShard12_sound 6 3 6 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_6 c l h hl hnt h1 h2 h3).2
    | 7, _ => exact (checkSwarShard12_sound 6 3 7 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_7 c l h hl hnt h1 h2 h3).2
    | 8, _ => exact (checkSwarShard12_sound 6 3 8 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_8 c l h hl hnt h1 h2 h3).2
    | 9, _ => exact (checkSwarShard12_sound 6 3 9 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_9 c l h hl hnt h1 h2 h3).2
    | 10, _ => exact (checkSwarShard12_sound 6 3 10 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_10 c l h hl hnt h1 h2 h3).2
    | 11, _ => exact (checkSwarShard12_sound 6 3 11 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_11 c l h hl hnt h1 h2 h3).2
    | 12, _ => exact (checkSwarShard12_sound 6 3 12 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_12 c l h hl hnt h1 h2 h3).2
    | 13, _ => exact (checkSwarShard12_sound 6 3 13 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_13 c l h hl hnt h1 h2 h3).2
    | 14, _ => exact (checkSwarShard12_sound 6 3 14 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_14 c l h hl hnt h1 h2 h3).2
    | 15, _ => exact (checkSwarShard12_sound 6 3 15 6 (by omega) trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 hpw finalLenOk_1.2.2.1 swarOk_P1_15 c l h hl hnt h1 h2 h3).2
    | n + 16, hlt => omega
  have hL := hsw _ _ hmc_lt hml_lt hnc hc2L hc1L hl3L
  have hR := hsw _ _ hsmc_lt hmr_lt hns hc2R hc1R hl3R
  have hB := (checkBridgeShard_sound 6 trisCP1 symCP1 c2l1P1 lrTrisP1 17236176413 mCWMP1 capP1 0 1024 hlr_b bridgeOk_P1 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
  omega

theorem probe_score_le_2 {S' : Set (ℝ × ℝ)} (hfree : AvoidsUnitTri2 S') (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    let mc := mcOf S' 2 t θ refl; let ml := mlOf S' 2 t θ refl; let mr := mrOf S' 2 t θ refl
    evalWM (unpackWMSparse mCWMP2) mc +
    evalWM (unpackWMSparse mCLWMP2) ((mc <<< 17) ||| ml) +
    evalWM (unpackWMSparse mCLWMP2) ((symMcOf symCP2 mc <<< 17) ||| mr) ≤ 15927889872 := by
  obtain ⟨hnc, hns, hc2L, hc1L, hl3L, hc2R, hc1R, hl3R, hlr, hlr_b⟩ := probe_tri_free hfree (p := 2) (by omega) probeGeomP2Ok t θ refl
  have hmc_lt : mcOf S' 2 t θ refl < 32 := by simpa [mcOf, mcPts, probeNC] using maskOfPts_lt S' (mcPts 2) t θ refl
  have hsmc_lt : symMcOf symCP2 (mcOf S' 2 t θ refl) < 32 := by
    change symMcOf symCP2 (mcOf S' 2 t θ refl) < 2 ^ 5
    apply lt_two_pow_of_testBit; intro k hk
    obtain ⟨_, _, hsym, _⟩ := probe_sym_lOrd_ok 2 (by omega)
    have hsym' : ∀ i < 5, symCP2.getD i 0 < 5 ∧ symCP2.getD (symCP2.getD i 0) 0 = i := hsym
    rw [testBit_symMcOf (nC := 5) (by decide) hsym' hmc_lt, ite_eq_right (by omega)]
  have hml_lt : mlOf S' 2 t θ refl < 2 ^ 17 := by simpa [mlOf, mlPts, probeLOrder, lOrderP2] using maskOfPts_lt S' (mlPts 2) t θ refl
  have hmr_lt : mrOf S' 2 t θ refl < 2 ^ 17 := by simpa [mrOf, mrPts, probeLOrder, lOrderP2] using maskOfPts_lt S' (mrPts 2) t θ refl
  have hpw := isStrictlyAsc_sound _ finalLenOk_2.2.2.2
  have hsw : ∀ c l, c < 32 → l < 2 ^ 17 → noTri trisCP2 c = true →
      (∀ q ∈ c2l1P2, (q.1 &&& c) == q.1 → (q.2 &&& l) != q.2) →
      (∀ q ∈ c1l2P2, (q.1 &&& c) == q.1 → (q.2 &&& l) != q.2) →
      (∀ lm ∈ l3P2, (lm &&& l) != lm) →
      evalWM (unpackWMSparse mCLWMP2) ((c <<< 17) ||| l) ≤ (laneGet (capP2 c).2 (l % 2 ^ (capP2 c).1) : Int) - (capBiasVal : Int) := by
    intro c l hc hl hnt h1 h2 h3
    have hq : c >>> 3 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
    match h : c >>> 3, hq with
    | 0, _ => exact (checkSwarShard12_sound 3 5 0 11 (by omega) trisCP2 c2l1P2 c1l2P2 l3P2 mCLWMP2 capP2 hpw finalLenOk_2.2.2.1 swarOk_P2_0 c l h hl hnt h1 h2 h3).2
    | 1, _ => exact (checkSwarShard12_sound 3 5 1 11 (by omega) trisCP2 c2l1P2 c1l2P2 l3P2 mCLWMP2 capP2 hpw finalLenOk_2.2.2.1 swarOk_P2_1 c l h hl hnt h1 h2 h3).2
    | 2, _ => exact (checkSwarShard12_sound 3 5 2 11 (by omega) trisCP2 c2l1P2 c1l2P2 l3P2 mCLWMP2 capP2 hpw finalLenOk_2.2.2.1 swarOk_P2_2 c l h hl hnt h1 h2 h3).2
    | 3, _ => exact (checkSwarShard12_sound 3 5 3 11 (by omega) trisCP2 c2l1P2 c1l2P2 l3P2 mCLWMP2 capP2 hpw finalLenOk_2.2.2.1 swarOk_P2_3 c l h hl hnt h1 h2 h3).2
    | n + 4, hlt => omega
  have hL := hsw _ _ hmc_lt hml_lt hnc hc2L hc1L hl3L
  have hR := hsw _ _ hsmc_lt hmr_lt hns hc2R hc1R hl3R
  have hB : evalWM (unpackWMSparse mCWMP2) (mcOf S' 2 t θ refl) +
      ((laneGet (capP2 (mcOf S' 2 t θ refl)).2 (mlOf S' 2 t θ refl % 2 ^ (capP2 (mcOf S' 2 t θ refl)).1) : Int) - (capBiasVal : Int)) +
      ((laneGet (capP2 (symMcOf symCP2 (mcOf S' 2 t θ refl))).2 (mrOf S' 2 t θ refl % 2 ^ (capP2 (symMcOf symCP2 (mcOf S' 2 t θ refl))).1) : Int) - (capBiasVal : Int)) ≤ 15927889872 := by
    have hq : mcOf S' 2 t θ refl / 8 < 4 := by omega
    match h : mcOf S' 2 t θ refl / 8, hq with
    | 0, _ => exact (checkBridgeShard_sound 11 trisCP2 symCP2 c2l1P2 lrTrisP2 15927889872 mCWMP2 capP2 0 8 hlr_b bridgeOk_P2_0 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 1, _ => exact (checkBridgeShard_sound 11 trisCP2 symCP2 c2l1P2 lrTrisP2 15927889872 mCWMP2 capP2 8 8 hlr_b bridgeOk_P2_1 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 2, _ => exact (checkBridgeShard_sound 11 trisCP2 symCP2 c2l1P2 lrTrisP2 15927889872 mCWMP2 capP2 16 8 hlr_b bridgeOk_P2_2 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | 3, _ => exact (checkBridgeShard_sound 11 trisCP2 symCP2 c2l1P2 lrTrisP2 15927889872 mCWMP2 capP2 24 8 hlr_b bridgeOk_P2_3 _ _ _ (by omega) (by omega) hnc hc2L hc2R hlr).2.2
    | n + 4, hlt => omega
  omega

end C100a
