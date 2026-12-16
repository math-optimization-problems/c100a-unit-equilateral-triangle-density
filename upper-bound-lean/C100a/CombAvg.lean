module

public import C100a.CombVerifyWrap
import Mathlib.Tactic

/-!
# Final Combinatorial Averaging Theorem (`e2Avg_comb_bound`) for `C_100a v2.1`
-/

@[expose] public section

namespace C100a

open MeasureTheory Real Set Finset
open scoped Classical

theorem bProbe_sum_eq : (17302638979 : Int) + 17236176413 + 15927889872 = bInt := by decide

theorem e2Avg_comb_bound {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R) (hfree : AvoidsUnitTri2 S') :
    (vInt.sum : ℝ) * (volume S').toReal +
    (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 (ind2 S') (pqRadius pq)) pairClassesPQ cInInt).sum ≤
      (bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal := by
  let spAll := spItemsOf 0 singP0 pairsP0 ++ spItemsOf 1 singP1 pairsP1 ++ spItemsOf 2 singP2 pairsP2
  let trs := allTransfersShards.flatten
  let trAll := trs.flatMap trItems
  let allItems := spAll ++ trAll
  have hsp_ok : PatItemsOk spAll := fun it hit => by
    dsimp only [spAll] at hit; simp only [List.mem_append] at hit
    rcases hit with (a | b) | c
    · exact spItemsOf_ok 0 (by omega) _ _ it a
    · exact spItemsOf_ok 1 (by omega) _ _ it b
    · exact spItemsOf_ok 2 (by omega) _ _ it c
  have htr_ok : PatItemsOk trAll := fun it hit => by
    rcases List.mem_flatMap.mp hit with ⟨tr, htr, hm⟩
    exact (trItems_ok_and_zero S' tr (allTransfers_ok tr htr)).1 it hm
  have hall_ok : PatItemsOk allItems := fun it hit => by
    rcases List.mem_append.mp hit with a | b; exact hsp_ok it a; exact htr_ok it b
  have hpt : ∀ t θ refl, evalPatItems S' allItems t θ refl ≤ (bInt : ℝ) := fun t θ refl => by
    have hs0 := probe_score_le_0 hfree t θ refl
    have hs1 := probe_score_le_1 hfree t θ refl
    have hs2 := probe_score_le_2 hfree t θ refl
    have hsp0 := probe_sp_eval S' (p := 0) (by omega) probeGeomP0Ok t θ refl
    have hsp1 := probe_sp_eval S' (p := 1) (by omega) probeGeomP1Ok t θ refl
    have hsp2 := probe_sp_eval S' (p := 2) (by omega) probeGeomP2Ok t θ refl
    have htr_sum : ∀ (ls : List (Nat × Nat × List Nat × List Nat × Nat × Nat)), (∀ tr ∈ ls, checkOneTrW tr = true) →
        evalPatItems S' (ls.flatMap trItems) t θ refl =
        (((ls.map fun tr =>
          (trSideEvalC 0 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 (mcOf S' 0 t θ refl) +
           trSideEvalC 0 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 (mcOf S' 0 t θ refl) +
           trSideEvalCL 0 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 ((mcOf S' 0 t θ refl <<< 12) ||| mlOf S' 0 t θ refl) +
           trSideEvalCL 0 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 ((mcOf S' 0 t θ refl <<< 12) ||| mlOf S' 0 t θ refl) +
           trSideEvalCL 0 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 ((symMcOf symCP0 (mcOf S' 0 t θ refl) <<< 12) ||| mrOf S' 0 t θ refl) +
           trSideEvalCL 0 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 ((symMcOf symCP0 (mcOf S' 0 t θ refl) <<< 12) ||| mrOf S' 0 t θ refl)) +
          (trSideEvalC 1 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 (mcOf S' 1 t θ refl) +
           trSideEvalC 1 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 (mcOf S' 1 t θ refl) +
           trSideEvalCL 1 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 ((mcOf S' 1 t θ refl <<< 15) ||| mlOf S' 1 t θ refl) +
           trSideEvalCL 1 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 ((mcOf S' 1 t θ refl <<< 15) ||| mlOf S' 1 t θ refl) +
           trSideEvalCL 1 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 ((symMcOf symCP1 (mcOf S' 1 t θ refl) <<< 15) ||| mrOf S' 1 t θ refl) +
           trSideEvalCL 1 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 ((symMcOf symCP1 (mcOf S' 1 t θ refl) <<< 15) ||| mrOf S' 1 t θ refl)) +
          (trSideEvalC 2 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 (mcOf S' 2 t θ refl) +
           trSideEvalC 2 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 (mcOf S' 2 t θ refl) +
           trSideEvalCL 2 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 ((mcOf S' 2 t θ refl <<< 17) ||| mlOf S' 2 t θ refl) +
           trSideEvalCL 2 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 ((mcOf S' 2 t θ refl <<< 17) ||| mlOf S' 2 t θ refl) +
           trSideEvalCL 2 tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 ((symMcOf symCP2 (mcOf S' 2 t θ refl) <<< 17) ||| mrOf S' 2 t θ refl) +
           trSideEvalCL 2 tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 ((symMcOf symCP2 (mcOf S' 2 t θ refl) <<< 17) ||| mrOf S' 2 t θ refl))).sum : Int) : ℝ) := by
      intro ls; induction ls with
      | nil => intro _; simp [evalPatItems]
      | cons tr r ih =>
          intro hls; have ho := trItems_ok_and_zero S' tr (hls tr (List.mem_cons_self ..))
          obtain ⟨_, _, hpa, hpb, hkl, hvl, hbdu, hbdv, hwu, hwv, htp, htn⟩ := ho
          have ea := fun tp => trSide_eval_eq S' tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 hpa hkl hbdu hwu htp htn t θ refl
          have eb := fun tp => trSide_eval_eq S' tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 hpb (by omega) hbdv hwv (by rwa [hvl]) (by rwa [hvl]) t θ refl
          have ea0 := ea 0; have ea1 := ea 1; have ea2 := ea 2
          have eb0 := eb 0; have eb1 := eb 1; have eb2 := eb 2
          have hsym0 : probeSymC 0 = symCP0 := rfl; have hsym1 : probeSymC 1 = symCP1 := rfl; have hsym2 : probeSymC 2 = symCP2 := rfl
          have hnl0 : probeNL 0 = 12 := rfl; have hnl1 : probeNL 1 = 15 := rfl; have hnl2 : probeNL 2 = 17 := rfl
          dsimp only at ea0 ea1 ea2 eb0 eb1 eb2
          simp only [↓reduceIte, Bool.false_eq_true, hsym0, hsym1, hsym2, hnl0, hnl1, hnl2] at ea0 ea1 ea2 eb0 eb1 eb2
          have hif : ∀ (p : Nat) (v : ℝ), p < 3 → (if p = 0 then v else 0) + (if p = 1 then v else 0) + (if p = 2 then v else 0) = v := fun p v hp => by
            have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
            rcases hp3 with rfl | rfl | rfl <;> simp
          have hca := hif tr.1 (2 * ((laneGet tr.2.2.2.2.1 0 : Int) - (laneGet tr.2.2.2.2.2 0 : Int) : ℝ) + evalPatItems S' (trSideItems tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2) t θ refl) hpa
          have hcb := hif tr.2.1 (2 * ((laneGet tr.2.2.2.2.2 0 : Int) - (laneGet tr.2.2.2.2.1 0 : Int) : ℝ) + evalPatItems S' (trSideItems tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2) t θ refl) hpb
          have ihr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [List.flatMap_cons, trItems, evalPatItems, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Int.cast_add] at ea0 ea1 ea2 eb0 eb1 eb2 hca hcb ihr ⊢
          push_cast at ea0 ea1 ea2 eb0 eb1 eb2 hca hcb ihr ⊢
          linarith [ea0, ea1, ea2, eb0, eb1, eb2, hca, hcb, ihr]
    have hadd_map : ∀ (f g : (Nat × Nat × List Nat × List Nat × Nat × Nat) → Int),
        (trs.map fun x => f x + g x).sum = (trs.map f).sum + (trs.map g).sum := fun f g => by
      clear * -; induction trs with | nil => simp | cons x r ih => simp [ih]; omega
    have hts := htr_sum trs allTransfers_ok
    have hd0C := mono_decomp_C_0 (mcOf S' 0 t θ refl)
    have hd0L := mono_decomp_CL_0 ((mcOf S' 0 t θ refl <<< 12) ||| mlOf S' 0 t θ refl)
    have hd0R := mono_decomp_CL_0 ((symMcOf symCP0 (mcOf S' 0 t θ refl) <<< 12) ||| mrOf S' 0 t θ refl)
    have hd1C := mono_decomp_C_1 (mcOf S' 1 t θ refl)
    have hd1L := mono_decomp_CL_1 ((mcOf S' 1 t θ refl <<< 15) ||| mlOf S' 1 t θ refl)
    have hd1R := mono_decomp_CL_1 ((symMcOf symCP1 (mcOf S' 1 t θ refl) <<< 15) ||| mrOf S' 1 t θ refl)
    have hd2C := mono_decomp_C_2 (mcOf S' 2 t θ refl)
    have hd2L := mono_decomp_CL_2 ((mcOf S' 2 t θ refl <<< 17) ||| mlOf S' 2 t θ refl)
    have hd2R := mono_decomp_CL_2 ((symMcOf symCP2 (mcOf S' 2 t θ refl) <<< 17) ||| mrOf S' 2 t θ refl)
    have htot_eq : evalPatItems S' allItems t θ refl =
        ((evalWM (unpackWMSparse mCWMP0) (mcOf S' 0 t θ refl) + evalWM (unpackWMSparse mCLWMP0) ((mcOf S' 0 t θ refl <<< 12) ||| mlOf S' 0 t θ refl) + evalWM (unpackWMSparse mCLWMP0) ((symMcOf symCP0 (mcOf S' 0 t θ refl) <<< 12) ||| mrOf S' 0 t θ refl)) +
         (evalWM (unpackWMSparse mCWMP1) (mcOf S' 1 t θ refl) + evalWM (unpackWMSparse mCLWMP1) ((mcOf S' 1 t θ refl <<< 15) ||| mlOf S' 1 t θ refl) + evalWM (unpackWMSparse mCLWMP1) ((symMcOf symCP1 (mcOf S' 1 t θ refl) <<< 15) ||| mrOf S' 1 t θ refl)) +
         (evalWM (unpackWMSparse mCWMP2) (mcOf S' 2 t θ refl) + evalWM (unpackWMSparse mCLWMP2) ((mcOf S' 2 t θ refl <<< 17) ||| mlOf S' 2 t θ refl) + evalWM (unpackWMSparse mCLWMP2) ((symMcOf symCP2 (mcOf S' 2 t θ refl) <<< 17) ||| mrOf S' 2 t θ refl)) : Int) := by
      have hsym0 : probeSymC 0 = symCP0 := rfl; have hsym1 : probeSymC 1 = symCP1 := rfl; have hsym2 : probeSymC 2 = symCP2 := rfl
      have hnl0 : probeNL 0 = 12 := rfl; have hnl1 : probeNL 1 = 15 := rfl; have hnl2 : probeNL 2 = 17 := rfl
      dsimp only [trs] at hadd_map hts
      dsimp only at hsp0 hsp1 hsp2
      simp only [allItems, spAll, trAll, evalPatItems, List.map_append, List.sum_append, hsym0, hsym1, hsym2, hnl0, hnl1, hnl2] at hsp0 hsp1 hsp2 hts ⊢
      rw [hd0C, hd0L, hd0R, hd1C, hd1L, hd1R, hd2C, hd2L, hd2R]
      simp only [hadd_map] at hts ⊢
      push_cast at hsp0 hsp1 hsp2 hts ⊢
      linarith [hsp0, hsp1, hsp2, hts]
    have hle_int : ((evalWM (unpackWMSparse mCWMP0) (mcOf S' 0 t θ refl) + evalWM (unpackWMSparse mCLWMP0) ((mcOf S' 0 t θ refl <<< 12) ||| mlOf S' 0 t θ refl) + evalWM (unpackWMSparse mCLWMP0) ((symMcOf symCP0 (mcOf S' 0 t θ refl) <<< 12) ||| mrOf S' 0 t θ refl)) +
        (evalWM (unpackWMSparse mCWMP1) (mcOf S' 1 t θ refl) + evalWM (unpackWMSparse mCLWMP1) ((mcOf S' 1 t θ refl <<< 15) ||| mlOf S' 1 t θ refl) + evalWM (unpackWMSparse mCLWMP1) ((symMcOf symCP1 (mcOf S' 1 t θ refl) <<< 15) ||| mrOf S' 1 t θ refl)) +
        (evalWM (unpackWMSparse mCWMP2) (mcOf S' 2 t θ refl) + evalWM (unpackWMSparse mCLWMP2) ((mcOf S' 2 t θ refl <<< 17) ||| mlOf S' 2 t θ refl) + evalWM (unpackWMSparse mCLWMP2) ((symMcOf symCP2 (mcOf S' 2 t θ refl) <<< 17) ||| mrOf S' 2 t θ refl))) ≤ bInt := by
      have hbp := bProbe_sum_eq; dsimp only at hs0 hs1 hs2; clear * - hbp hs0 hs1 hs2; omega
    rw [htot_eq]; exact_mod_cast hle_int
  have hle := e2Avg_evalPatItems_le_const hR hSm hSsub hall_ok (bInt : ℝ) hpt
  have htr_z : (trAll.map fun it => it.1 * e2Avg (patInd S' it.2)).sum = 0 := by
    have hsf : ∀ (l : List (Nat × Nat × List Nat × List Nat × Nat × Nat)) (f : _ → List ℝ),
        (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := fun l f => by
      induction l with | nil => simp | cons a r ih => simp [List.flatMap_cons, List.sum_append, ih]
    dsimp only [trAll]; rw [List.map_flatMap, hsf]
    refine List.sum_eq_zero fun v hv => by
      rcases List.mem_map.mp hv with ⟨tr, htr, rfl⟩
      exact (trItems_ok_and_zero S' tr (allTransfers_ok tr htr)).2.1
  have hpm := pairsAndHm_sound hR hSm hSsub
  dsimp only [allItems] at hle; rw [List.map_append, List.sum_append, htr_z, add_zero] at hle
  exact hpm.trans hle

end C100a
