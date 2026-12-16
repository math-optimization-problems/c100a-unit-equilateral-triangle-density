module

public import C100a.CombAvgHelpers
import Mathlib.Tactic

/-!
# Soundness of `probeGeomP{0,1,2}Ok`, `pairsAndHmOk`, and Transfer Cancellation (`C_100a v2.1`)
-/

@[expose] public section

namespace C100a

open MeasureTheory Real Set Finset
open scoped Classical

/-! ## 1. `bitsOfMask` & Unit-Triangle Freeness -/

lemma bitsOfMask_mem : ∀ (k m b : Nat) (acc : List Nat) (x : Nat),
    x ∈ bitsOfMask k m b acc ↔ x ∈ acc ∨ (b ≤ x ∧ x < b + k ∧ Nat.testBit m (x - b) = true)
  | 0, _, _, acc, x => by simp [bitsOfMask]; omega
  | k + 1, m, b, acc, x => by
      simp only [bitsOfMask]
      rw [bitsOfMask_mem k (m >>> 1) (b + 1)]
      by_cases hm0 : (m &&& 1) == 1
      · have hmb : Nat.testBit m 0 = true := by rw [Nat.testBit_zero]; have := beq_iff_eq.mp hm0; rw [Nat.and_one_is_mod] at this; simp [this]
        simp only [hm0, ↓reduceIte, List.mem_cons]; constructor
        · rintro ((rfl | ha) | ⟨h1, h2, h3⟩)
          · exact Or.inr ⟨le_rfl, by omega, by simpa using hmb⟩
          · exact Or.inl ha
          · exact Or.inr ⟨by omega, by omega, by rwa [Nat.testBit_shiftRight, show 1 + (x - (b + 1)) = x - b by omega] at h3⟩
        · rintro (ha | ⟨h1, h2, h3⟩)
          · exact Or.inl (Or.inr ha)
          · by_cases hxb : x = b
            · subst hxb; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨by omega, by omega, by rwa [Nat.testBit_shiftRight, show 1 + (x - (b + 1)) = x - b by omega]⟩
      · have hmb : Nat.testBit m 0 = false := by rw [Nat.testBit_zero]; have : m &&& 1 ≠ 1 := fun hc => hm0 (beq_iff_eq.mpr hc); rw [Nat.and_one_is_mod] at this; simp [show m % 2 = 0 by omega]
        simp only [hm0, Bool.false_eq_true, ↓reduceIte]; constructor
        · rintro (ha | ⟨h1, h2, h3⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨by omega, by omega, by rwa [Nat.testBit_shiftRight, show 1 + (x - (b + 1)) = x - b by omega] at h3⟩
        · rintro (ha | ⟨h1, h2, h3⟩)
          · exact Or.inl ha
          · by_cases hxb : x = b
            · subst hxb; simp [hmb] at h3
            · exact Or.inr ⟨by omega, by omega, by rwa [Nat.testBit_shiftRight, show 1 + (x - (b + 1)) = x - b by omega]⟩

lemma unitTri_not_all_in {S' : Set (ℝ × ℝ)} (hfree : AvoidsUnitTri2 S')
    (cs : List (Int × Int × Int × Int)) (vs : List Nat) (hok : isUnitTriVerts cs vs = true)
    (f : Nat → ℝ × ℝ) (hf : ∀ u v, u < cs.length → v < cs.length → sqDist2 (f u) (f v) = sqDist2 (ptV2 (cs.getD u (0,0,0,0))) (ptV2 (cs.getD v (0,0,0,0)))) :
    ¬ ∀ v ∈ vs, f v ∈ S' := by
  intro hall
  match vs, hok with
  | [a, b, c], hok =>
      simp only [isUnitTriVerts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨ha, hb, hc⟩, hab⟩, hbc⟩, hac⟩ := hok
      have hd : ∀ u v, u < cs.length → v < cs.length → dist2V2Pure (cs.getD u (0,0,0,0)) (cs.getD v (0,0,0,0)) = (1296, 0) → sqDist2 (f u) (f v) = 1 := fun u v hu hv heq => by
        rw [hf u v hu hv]; have h1 := ptV2_sqDist (cs.getD u (0,0,0,0)) (cs.getD v (0,0,0,0))
        rw [show dist2V2 _ _ = (1296, 0) from heq] at h1; norm_num at h1; exact h1
      exact hfree _ (hall a (by simp)) _ (hall b (by simp)) _ (hall c (by simp))
        (hd a b ha hb hab) (hd b c hb hc hbc) (hd a c ha hc hac)
  | [], hok => simp [isUnitTriVerts] at hok
  | [_], hok => simp [isUnitTriVerts] at hok
  | [_, _], hok => simp [isUnitTriVerts] at hok
  | _ :: _ :: _ :: _ :: _, hok => simp [isUnitTriVerts] at hok

lemma probe_tri_free {S' : Set (ℝ × ℝ)} (hfree : AvoidsUnitTri2 S') {p : Nat} (hp : p < 3)
    {kB : Nat} {trisC : List Nat} {c2l1 c1l2 : List (Nat × Nat)} {l3 : List Nat} {lrTris : List (Nat × Nat × Nat)}
    {sing : List Int} {pairs : List (Nat × Nat × Int)} {spC spCL : List (Nat × List (Nat × Nat))}
    (hok : checkProbeGeomOk (probeCoords p) (probeNC p) (probeNL p) kB (probeSymC p) (probeLOrder p) trisC c2l1 c1l2 l3 lrTris sing pairs spC spCL = true)
    (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    let mc := mcOf S' p t θ refl; let ml := mlOf S' p t θ refl; let mr := mrOf S' p t θ refl
    let smc := symMcOf (probeSymC p) mc
    noTri trisC mc = true ∧ noTri trisC smc = true ∧
    (∀ q ∈ c2l1, (q.1 &&& mc) == q.1 → (q.2 &&& ml) != q.2) ∧
    (∀ q ∈ c1l2, (q.1 &&& mc) == q.1 → (q.2 &&& ml) != q.2) ∧
    (∀ lm ∈ l3, (lm &&& ml) != lm) ∧
    (∀ q ∈ c2l1, (q.1 &&& smc) == q.1 → (q.2 &&& mr) != q.2) ∧
    (∀ q ∈ c1l2, (q.1 &&& smc) == q.1 → (q.2 &&& mr) != q.2) ∧
    (∀ lm ∈ l3, (lm &&& mr) != lm) ∧
    (∀ q ∈ lrTris, (q.1 &&& mc) == q.1 → (q.2.1 &&& ml) == q.2.1 → (q.2.2 &&& mr) != q.2.2) ∧
    (∀ q ∈ lrTris, q.2.1 < 2 ^ kB ∧ q.2.2 < 2 ^ kB) := by
  set cs := probeCoords p; set nC := probeNC p; set nL := probeNL p
  set symC := probeSymC p; set lOrd := probeLOrder p
  set sym := applySym nC nL symC
  set mc := mcOf S' p t θ refl; set ml := mlOf S' p t θ refl; set mr := mrOf S' p t θ refl
  set smc := symMcOf symC mc
  obtain ⟨hclen, hllen, hsym, hlOrd⟩ := probe_sym_lOrd_ok p hp
  have hsym_len : symC.length = nC := by
    have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hmc_lt : mc < 2 ^ nC := by simpa [mc, mcOf, mcPts] using maskOfPts_lt S' (mcPts p) t θ refl
  have hml_lt : ml < 2 ^ nL := by simpa [ml, mlOf, mlPts, hllen] using maskOfPts_lt S' (mlPts p) t θ refl
  have hmr_lt : mr < 2 ^ nL := by simpa [mr, mrOf, mrPts, hllen] using maskOfPts_lt S' (mrPts p) t θ refl
  unfold checkProbeGeomOk at hok; simp only [Bool.and_eq_true] at hok
  have hlr_all := List.all_eq_true.mp hok.2
  have hl3_all := List.all_eq_true.mp hok.1.2
  have hc1_all := List.all_eq_true.mp hok.1.1.2
  have hc2_all := List.all_eq_true.mp hok.1.1.1.2
  have htc_all := List.all_eq_true.mp hok.1.1.1.1.2
  obtain ⟨t₀, θ₀, r₀, hisom⟩ := probe_sym_isom p hp
  let fL : Nat → ℝ × ℝ := fun i => rigid2 t θ refl (ptV2 (cs.getD i (0,0,0,0)))
  let fR : Nat → ℝ × ℝ := fun i => rigid2 t θ refl (ptV2 (cs.getD (sym i) (0,0,0,0)))
  have hfL : ∀ u v, u < cs.length → v < cs.length → sqDist2 (fL u) (fL v) = sqDist2 (ptV2 (cs.getD u (0,0,0,0))) (ptV2 (cs.getD v (0,0,0,0))) :=
    fun u v _ _ => sqDist2_rigid2 t θ refl _ _
  have hfR : ∀ u v, u < cs.length → v < cs.length → sqDist2 (fR u) (fR v) = sqDist2 (ptV2 (cs.getD u (0,0,0,0))) (ptV2 (cs.getD v (0,0,0,0))) :=
    fun u v hu hv => by dsimp only [fR]; rw [sqDist2_rigid2, ← hisom u hu, ← hisom v hv, sqDist2_rigid2]
  have hmc_in : ∀ cm v, (cm &&& mc) == cm → v ∈ bitsOfMask nC cm 0 [] → fL v ∈ S' := fun cm v hsub hv => by
    rw [bitsOfMask_mem] at hv; rcases hv with h | ⟨_, hvn, hbv⟩; simp at h
    have hv' : v < probeNC p := by omega
    have hmem := (testBit_sub_iff _ _).mp hsub v (by simpa using hbv)
    dsimp only [mc, mcOf] at hmem; rw [testBit_maskOfPts, show (mcPts p).length = probeNC p by simp [mcPts], ite_eq_left hv', decide_eq_true_eq] at hmem
    have hgv : (mcPts p).getD v (0, 0) = ptV2 (cs.getD v (0, 0, 0, 0)) := by
      rw [list_getD_eq_getElem _ _ (by simp [mcPts]; exact hv')]; simp only [mcPts, List.getElem_map, List.getElem_range, cs]
    rwa [hgv] at hmem
  have hsmc_in : ∀ cm v, (cm &&& smc) == cm → v ∈ bitsOfMask nC cm 0 [] → fR v ∈ S' := fun cm v hsub hv => by
    rw [bitsOfMask_mem] at hv; rcases hv with h | ⟨_, hvn, hbv⟩; simp at h
    have hv' : v < probeNC p := by omega
    have hmem := (testBit_sub_iff _ _).mp hsub v (by simpa using hbv)
    dsimp only [smc] at hmem; rw [testBit_symMcOf hsym_len hsym hmc_lt v, ite_eq_left hv'] at hmem
    have hsv' : (probeSymC p).getD v 0 < probeNC p := (hsym v hv').1
    dsimp only [mc, mcOf, symC] at hmem; rw [testBit_maskOfPts, show (mcPts p).length = probeNC p by simp [mcPts], ite_eq_left hsv', decide_eq_true_eq] at hmem
    have hgv : (mcPts p).getD ((probeSymC p).getD v 0) (0, 0) = ptV2 (cs.getD ((probeSymC p).getD v 0) (0, 0, 0, 0)) := by
      rw [list_getD_eq_getElem _ _ (by simp [mcPts]; exact hsv')]; simp only [mcPts, List.getElem_map, List.getElem_range, cs]
    dsimp only [fR, sym, applySym]; rw [ite_eq_left hv']; rwa [hgv] at hmem
  have hml_in : ∀ lm v, (lm &&& ml) == lm → v ∈ lMaskToVerts nC nL lOrd lm → fL v ∈ S' := fun lm v hsub hv => by
    unfold lMaskToVerts at hv; rcases List.mem_map.mp hv with ⟨idx, hi, rfl⟩
    rw [bitsOfMask_mem] at hi; rcases hi with h | ⟨_, hvn, hbv⟩; simp at h
    have hi' : idx < probeNL p := by omega
    have hmem := (testBit_sub_iff _ _).mp hsub idx (by simpa using hbv)
    dsimp only [ml, mlOf] at hmem; rw [testBit_maskOfPts, show (mlPts p).length = probeNL p by simp [mlPts, hllen], ite_eq_left hi', decide_eq_true_eq] at hmem
    have hgv : (mlPts p).getD idx (0, 0) = ptV2 (cs.getD (nC + lOrd.getD idx 0) (0, 0, 0, 0)) := by
      rw [list_getD_eq_getElem _ _ (by simp [mlPts, hllen]; exact hi')]; simp only [mlPts, List.getElem_map, cs, nC, lOrd]
      rw [← list_getD_eq_getElem (probeLOrder p) 0 (by rw [hllen]; exact hi')]
    rwa [hgv] at hmem
  have hmr_inR : ∀ rm v, (rm &&& mr) == rm → v ∈ lMaskToVerts (nC + nL) nL lOrd rm → fL v ∈ S' := fun rm v hsub hv => by
    unfold lMaskToVerts at hv; rcases List.mem_map.mp hv with ⟨idx, hi, rfl⟩
    rw [bitsOfMask_mem] at hi; rcases hi with h | ⟨_, hvn, hbv⟩; simp at h
    have hi' : idx < probeNL p := by omega
    have hmem := (testBit_sub_iff _ _).mp hsub idx (by simpa using hbv)
    dsimp only [mr, mrOf] at hmem; rw [testBit_maskOfPts, show (mrPts p).length = probeNL p by simp [mrPts, hllen], ite_eq_left hi', decide_eq_true_eq] at hmem
    have hgv : (mrPts p).getD idx (0, 0) = ptV2 (cs.getD (nC + nL + lOrd.getD idx 0) (0, 0, 0, 0)) := by
      rw [list_getD_eq_getElem _ _ (by simp [mrPts, hllen]; exact hi')]; simp only [mrPts, List.getElem_map, cs, nC, nL, lOrd]
      rw [← list_getD_eq_getElem (probeLOrder p) 0 (by rw [hllen]; exact hi')]
    rwa [hgv] at hmem
  have hmr_inL : ∀ lm v, (lm &&& mr) == lm → v ∈ lMaskToVerts nC nL lOrd lm → fR v ∈ S' := fun lm v hsub hv => by
    unfold lMaskToVerts at hv; rcases List.mem_map.mp hv with ⟨idx, hi, rfl⟩
    rw [bitsOfMask_mem] at hi; rcases hi with h | ⟨_, hvn, hbv⟩; simp at h
    have hi' : idx < probeNL p := by omega
    have hlj : lOrd.getD idx 0 < nL := (hlOrd idx hi').1
    have hmem := (testBit_sub_iff _ _).mp hsub idx (by simpa using hbv)
    dsimp only [mr, mrOf] at hmem; rw [testBit_maskOfPts, show (mrPts p).length = probeNL p by simp [mrPts, hllen], ite_eq_left hi', decide_eq_true_eq] at hmem
    have hgv : (mrPts p).getD idx (0, 0) = ptV2 (cs.getD (nC + nL + lOrd.getD idx 0) (0, 0, 0, 0)) := by
      rw [list_getD_eq_getElem _ _ (by simp [mrPts, hllen]; exact hi')]; simp only [mrPts, List.getElem_map, cs, nC, nL, lOrd]
      rw [← list_getD_eq_getElem (probeLOrder p) 0 (by rw [hllen]; exact hi')]
    have hsym_v : sym (nC + lOrd.getD idx 0) = nC + nL + lOrd.getD idx 0 := by
      dsimp only [sym, applySym]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fR]; rw [hsym_v]; rwa [hgv] at hmem
  have bne_of_not : ∀ {a b : Nat}, ¬ ((a &&& b) == a) = true → ((a &&& b) != a) = true := fun {a b} h => by
    cases hx : (a &&& b) == a; simp [bne, hx]; exact absurd hx h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [noTri, List.all_eq_true, Bool.not_eq_true']; intro cm hcm
    cases hs : isSub cm mc; rfl
    exact absurd (hmc_in cm · hs) (unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (htc_all cm hcm)).2 fL hfL)
  · simp only [noTri, List.all_eq_true, Bool.not_eq_true']; intro cm hcm
    cases hs : isSub cm smc; rfl
    exact absurd (hsmc_in cm · hs) (unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (htc_all cm hcm)).2 fR hfR)
  · intro q hq h1; apply bne_of_not; intro h2
    exact unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (hc2_all q hq)).2 fL hfL fun v hv => by
      rcases List.mem_append.mp hv with a | b; exact hmc_in q.1 v h1 a; exact hml_in q.2 v h2 b
  · intro q hq h1; apply bne_of_not; intro h2
    exact unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (hc1_all q hq)).2 fL hfL fun v hv => by
      rcases List.mem_append.mp hv with a | b; exact hmc_in q.1 v h1 a; exact hml_in q.2 v h2 b
  · intro lm hlm; apply bne_of_not; intro h1
    exact unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (hl3_all lm hlm)).2 fL hfL (hml_in lm · h1)
  · intro q hq h1; apply bne_of_not; intro h2
    exact unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (hc2_all q hq)).2 fR hfR fun v hv => by
      rcases List.mem_append.mp hv with a | b; exact hsmc_in q.1 v h1 a; exact hmr_inL q.2 v h2 b
  · intro q hq h1; apply bne_of_not; intro h2
    exact unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (hc1_all q hq)).2 fR hfR fun v hv => by
      rcases List.mem_append.mp hv with a | b; exact hsmc_in q.1 v h1 a; exact hmr_inL q.2 v h2 b
  · intro lm hlm; apply bne_of_not; intro h1
    exact unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (hl3_all lm hlm)).2 fR hfR (hmr_inL lm · h1)
  · intro q hq h1 h2; apply bne_of_not; intro h3
    exact unitTri_not_all_in hfree cs _ (Bool.and_eq_true _ _ |>.mp (hlr_all q hq)).2 fL hfL fun v hv => by
      rcases List.mem_append.mp hv with ab | c
      · rcases List.mem_append.mp ab with a | b; exact hmc_in q.1 v h1 a; exact hml_in q.2.1 v h2 b
      · exact hmr_inR q.2.2 v h3 c
  · intro q hq; have h := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (hlr_all q hq)).1
    simp only [Nat.shiftLeft_eq, Nat.one_mul] at h; exact ⟨h.2.1, h.2.2⟩

/-! ## 2. Singleton/Pair Decomposition (`spWMC` & `spWMCL`) -/

noncomputable def spItemsOf (p : Nat) (sing : List Int) (pairs : List (Nat × Nat × Int)) : List (ℝ × List (ℝ × ℝ)) :=
  let cs := probeCoords p
  let sI := (List.range cs.length).map fun i => ((sing.getD i 0 : ℝ), [ptV2 (cs.getD i (0,0,0,0))])
  let pI := pairs.filterMap fun (i, j, w) =>
    if w == 0 then none else some ((w : ℝ), [ptV2 (cs.getD i (0,0,0,0)), ptV2 (cs.getD j (0,0,0,0))])
  sI ++ pI

private lemma evalWM_single_addLane (k : Nat) {w : Int} (hw : w.natAbs < 2 ^ 44) (m : Nat) :
    let pn := addLanePN (0, 0) (k &&& 4095) w
    evalWM [(k >>> 12, pn.1, pn.2)] m = if (k &&& m) == k then w else 0 := by
  have hi4 : k &&& 4095 < 2 ^ 12 := by rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  obtain ⟨_, hdiff⟩ := addLanePN_spec (pnBounded_zero 1 (by decide)) hi4 hw (by decide)
  simp only [evalWM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalMonoW]
  have hsingle : ∀ (t : Nat) (ht : t ∈ Finset.range (2 ^ 12)),
      (if (t &&& (m &&& 4095)) == t then (laneGet (addLanePN (0, 0) (k &&& 4095) w).1 t : Int) - (laneGet (addLanePN (0, 0) (k &&& 4095) w).2 t : Int) else 0) =
      if t = k &&& 4095 then (if ((k &&& 4095) &&& (m &&& 4095)) == (k &&& 4095) then w else 0) else 0 := fun t ht => by
    rw [hdiff t (Finset.mem_range.mp ht)]; simp only [laneGet, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_self, zero_add]
    by_cases hte : t = k &&& 4095
    · subst hte; simp
    · simp [hte]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hi4)]
  have hiff : (((k >>> 12) &&& (m >>> 12)) == (k >>> 12) && ((k &&& 4095) &&& (m &&& 4095)) == (k &&& 4095)) = ((k &&& m) == k) := by
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, testBit_sub_iff]; constructor
    · rintro ⟨hh, hl⟩ b hb
      by_cases hb12 : b < 12
      · have ht4 : ∀ x < 12, Nat.testBit 4095 x = true := by decide
        have := hl b (by rw [Nat.testBit_and, hb, ht4 b hb12]; rfl)
        rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1
      · have := hh (b - 12) (by rw [Nat.testBit_shiftRight, show 12 + (b - 12) = b by omega]; exact hb)
        rwa [Nat.testBit_shiftRight, show 12 + (b - 12) = b by omega] at this
    · intro hall; refine ⟨fun b hb => by rw [Nat.testBit_shiftRight] at hb ⊢; exact hall (12 + b) hb,
        fun b hb => by rw [Nat.testBit_and, Bool.and_eq_true] at hb ⊢; exact ⟨hall b hb.1, hb.2⟩⟩
  cases h1 : ((k >>> 12) &&& (m >>> 12)) == (k >>> 12) <;> cases h2 : ((k &&& 4095) &&& (m &&& 4095)) == (k &&& 4095) <;> simp_all

private lemma sub_bit_iff (i m : Nat) : (((1 <<< i) &&& m) == (1 <<< i)) = Nat.testBit m i := by
  apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff]; constructor
  · intro h; exact h i (by simp [Nat.shiftLeft_eq])
  · intro h b hb; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb; subst hb; exact h

private lemma sub_two_bits_iff (i j m : Nat) :
    ((((1 <<< i) ||| (1 <<< j)) &&& m) == ((1 <<< i) ||| (1 <<< j))) = (Nat.testBit m i && Nat.testBit m j) := by
  apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, Bool.and_eq_true]; constructor
  · intro h; exact ⟨h i (by simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]),
                    h j (by simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow])⟩
  · rintro ⟨hi, hj⟩ b hb; rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
    rcases hb with rfl | rfl; exact hi; exact hj

lemma normPairs_fold_spec (n : Nat) (hn : n * n < 4096) (f : Nat → Nat) :
    ∀ (ps : List (Nat × Nat × Int)) (pn0 : Nat × Nat) (B : Nat),
      pnBounded B pn0 → B + ps.length * 2 ^ 44 ≤ 2 ^ 64 →
      (∀ e ∈ ps, e.2.2 == 0 || (decide (f e.1 < n ∧ f e.2.1 < n ∧ e.2.2.natAbs < 2 ^ 44))) →
      let pn := ps.foldl (fun pn (i, j, w) => if w == 0 then pn else
        let a := f i; let b := f j; addLanePN pn ((if a ≤ b then a else b) * n + (if a ≤ b then b else a)) w) pn0
      pnBounded (B + ps.length * 2 ^ 44) pn ∧
      ∀ idx < 2 ^ 12, (laneGet pn.1 idx : Int) - (laneGet pn.2 idx : Int) =
        ((laneGet pn0.1 idx : Int) - (laneGet pn0.2 idx : Int)) +
        (ps.map fun (i, j, w) => if w != 0 && (if f i ≤ f j then f i else f j) * n + (if f i ≤ f j then f j else f i) == idx then w else 0).sum
  | [], pn0, B, hpn, _, _ => ⟨by simpa using hpn, fun _ _ => by simp⟩
  | (i, j, w) :: r, pn0, B, hpn, hsum, hps => by
      have he := hps (i, j, w) (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul] at hsum ⊢
      by_cases hw : w = 0
      · subst hw; simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, List.map_cons, List.sum_cons, zero_add]
        obtain ⟨hb, hd⟩ := normPairs_fold_spec n hn f r pn0 (B + 2 ^ 44)
          ⟨hpn.1, hpn.2.1, fun k hk => ⟨by have := (hpn.2.2 k hk).1; omega, by have := (hpn.2.2 k hk).2; omega⟩⟩
          (by omega) (fun x hx => hps x (List.mem_cons_of_mem _ hx))
        exact ⟨by rwa [show B + (r.length * 2 ^ 44 + 2 ^ 44) = B + 2 ^ 44 + r.length * 2 ^ 44 by omega], hd⟩
      · have hwf : (w == 0) = false := beq_false_of_ne hw
        have hwt : (w != 0) = true := bne_iff_ne.mpr hw
        simp only [hwf, Bool.false_or, decide_eq_true_eq] at he
        set u := if f i ≤ f j then f i else f j; set v := if f i ≤ f j then f j else f i
        have hu : u < n := by dsimp only [u]; split_ifs <;> (first | exact he.1 | exact he.2.1)
        have hv : v < n := by dsimp only [v]; split_ifs <;> (first | exact he.1 | exact he.2.1)
        have hidx : u * n + v < 2 ^ 12 := by have := Nat.mul_le_mul_right n hu; rw [Nat.succ_mul] at this; clear * - this hv hn; omega
        obtain ⟨hb1, hd1⟩ := addLanePN_spec hpn hidx he.2.2 (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) B) hsum)
        obtain ⟨hb2, hd2⟩ := normPairs_fold_spec n hn f r _ (B + 2 ^ 44) hb1 (by rw [Nat.add_assoc, Nat.add_comm (2 ^ 44)]; exact hsum) (fun x hx => hps x (List.mem_cons_of_mem _ hx))
        simp only [hwf, Bool.false_eq_true, ↓reduceIte, hwt, Bool.true_and, List.map_cons, List.sum_cons]
        refine ⟨by rw [Nat.add_assoc, Nat.add_comm (2 ^ 44)] at hb2; exact hb2, fun idx hi => ?_⟩
        rw [hd2 idx hi, hd1 idx hi]; dsimp only [u, v]
        by_cases h : idx = (if f i ≤ f j then f i else f j) * n + (if f i ≤ f j then f j else f i)
        · subst h; simp only [beq_self_eq_true, ↓reduceIte, add_assoc]
        · simp only [h, ↓reduceIte, beq_false_of_ne (Ne.symm h), Bool.false_eq_true, add_zero, zero_add]

lemma probe_sp_eval (S' : Set (ℝ × ℝ)) {p kB : Nat} (hp : p < 3)
    {trisC : List Nat} {c2l1 c1l2 : List (Nat × Nat)} {l3 : List Nat} {lrTris : List (Nat × Nat × Nat)}
    {sing : List Int} {pairs : List (Nat × Nat × Int)} {spC spCL : List (Nat × List (Nat × Nat))}
    (hok : checkProbeGeomOk (probeCoords p) (probeNC p) (probeNL p) kB (probeSymC p) (probeLOrder p) trisC c2l1 c1l2 l3 lrTris sing pairs spC spCL = true)
    (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    let nL := probeNL p; let mc := mcOf S' p t θ refl; let ml := mlOf S' p t θ refl; let mr := mrOf S' p t θ refl
    let smc := symMcOf (probeSymC p) mc
    ((evalWM (unpackWMSparse spC) mc +
      evalWM (unpackWMSparse spCL) ((mc <<< nL) ||| ml) +
      evalWM (unpackWMSparse spCL) ((smc <<< nL) ||| mr) : Int) : ℝ) =
    evalPatItems S' (spItemsOf p sing pairs) t θ refl := by
  set cs := probeCoords p; set nC := probeNC p; set nL := probeNL p; set n := nC + nL + nL
  set symC := probeSymC p; set lOrd := probeLOrder p; set sym := applySym nC nL symC
  set mc := mcOf S' p t θ refl; set ml := mlOf S' p t θ refl; set mr := mrOf S' p t θ refl
  set smc := symMcOf symC mc
  obtain ⟨hclen, hllen, hsym, hlOrd⟩ := probe_sym_lOrd_ok p hp
  have hsym_len : symC.length = nC := by
    have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hsym_lt : ∀ v < n, sym v < n := fun v hv => by
    dsimp only [sym, applySym]; split_ifs with h1 h2
    · exact lt_of_lt_of_le (hsym v h1).1 (by omega)
    · omega
    · omega
  have hmc_lt : mc < 2 ^ nC := by simpa [mc, mcOf, mcPts] using maskOfPts_lt S' (mcPts p) t θ refl
  have hml_lt : ml < 2 ^ nL := by simpa [ml, mlOf, mlPts, hllen] using maskOfPts_lt S' (mlPts p) t θ refl
  have hmr_lt : mr < 2 ^ nL := by simpa [mr, mrOf, mrPts, hllen] using maskOfPts_lt S' (mrPts p) t θ refl
  unfold checkProbeGeomOk at hok
  obtain ⟨k1, _⟩ := (Bool.and_eq_true _ _).mp hok
  obtain ⟨k2, _⟩ := (Bool.and_eq_true _ _).mp k1
  obtain ⟨k3, _⟩ := (Bool.and_eq_true _ _).mp k2
  obtain ⟨k4, _⟩ := (Bool.and_eq_true _ _).mp k3
  obtain ⟨k5, _⟩ := (Bool.and_eq_true _ _).mp k4
  obtain ⟨k6, hspCL_z⟩ := (Bool.and_eq_true _ _).mp k5
  obtain ⟨k7, hspC_z⟩ := (Bool.and_eq_true _ _).mp k6
  obtain ⟨k8, hnp_eq_b⟩ := (Bool.and_eq_true _ _).mp k7
  obtain ⟨k9, _⟩ := (Bool.and_eq_true _ _).mp k8
  obtain ⟨k10, hpairs_ok_b⟩ := (Bool.and_eq_true _ _).mp k9
  obtain ⟨k11, hsing_sym_b⟩ := (Bool.and_eq_true _ _).mp k10
  obtain ⟨k12, _⟩ := (Bool.and_eq_true _ _).mp k11
  obtain ⟨k13, _⟩ := (Bool.and_eq_true _ _).mp k12
  obtain ⟨k14, _⟩ := (Bool.and_eq_true _ _).mp k13
  obtain ⟨k15, _⟩ := (Bool.and_eq_true _ _).mp k14
  obtain ⟨hspOk, hdims_b⟩ := (Bool.and_eq_true _ _).mp k15
  have hnp_eq := beq_iff_eq.mp hnp_eq_b
  have hpairs_ok := List.all_eq_true.mp hpairs_ok_b
  have hsing_sym := List.all_eq_true.mp hsing_sym_b
  have hdims := of_decide_eq_true hdims_b
  obtain ⟨s1, hspCL_m⟩ := (Bool.and_eq_true _ _).mp hspOk
  obtain ⟨s2, hspC_m⟩ := (Bool.and_eq_true _ _).mp s1
  obtain ⟨s3, _⟩ := (Bool.and_eq_true _ _).mp s2
  obtain ⟨s4, _⟩ := (Bool.and_eq_true _ _).mp s3
  obtain ⟨s5, _⟩ := (Bool.and_eq_true _ _).mp s4
  obtain ⟨s6, _⟩ := (Bool.and_eq_true _ _).mp s5
  obtain ⟨s7, hpairs_w⟩ := (Bool.and_eq_true _ _).mp s6
  obtain ⟨hlens, hsing_w⟩ := (Bool.and_eq_true _ _).mp s7
  clear hok k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 hspOk s1 s2 s3 s4 s5 s6 s7 hnp_eq_b hpairs_ok_b hsing_sym_b hdims_b
  simp only [decide_eq_true_eq] at hlens
  have hsing_wb : ∀ w ∈ sing, w.natAbs < 2 ^ 44 := fun w hw => by
    have := of_decide_eq_true (List.all_eq_true.mp hsing_w w hw); simpa [Nat.shiftLeft_eq] using this
  have hpairs_wb : ∀ q ∈ pairs, q.2.2.natAbs < 2 ^ 44 := fun q hq => by
    have := of_decide_eq_true (List.all_eq_true.mp hpairs_w q hq); simpa [Nat.shiftLeft_eq] using this
  have hsing_get : ∀ i < n, (sing.getD i 0).natAbs < 2 ^ 44 := fun i hi => by
    rw [list_getD_eq_getElem _ _ (by omega)]; exact hsing_wb _ (List.getElem_mem _)
  -- Helper: evaluate indicator of `v` in `S'`
  let indV : Nat → Bool := fun v => decide (rigid2 t θ refl (ptV2 (cs.getD v (0,0,0,0))) ∈ S')
  have hbit_mc : ∀ i < nC, Nat.testBit mc i = indV i := fun i hi => by
    have hi' : i < probeNC p := hi
    dsimp only [mc, mcOf, indV]; rw [testBit_maskOfPts, show (mcPts p).length = probeNC p by simp [mcPts], ite_eq_left hi']
    have hgi : (mcPts p).getD i (0, 0) = ptV2 (cs.getD i (0, 0, 0, 0)) := by
      rw [list_getD_eq_getElem _ _ (by simp [mcPts]; exact hi')]; simp only [mcPts, List.getElem_map, List.getElem_range, cs]
    rw [hgi]
  have hbit_CL : ∀ (useR : Bool) (v : Nat), v < nC + nL →
      let mCL := if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml
      Nat.testBit mCL (if v < nC then v + nL else findIdx lOrd (v - nC)) = indV (if useR then sym v else v) := fun useR v hv => by
    have hcb := congrArg (fun z => Nat.testBit z 0) (testBit_compressBits_CL S' hp t θ refl useR [v] (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hv))
    rw [testBit_compressBits, testBit_maskOfPts] at hcb
    simp only [List.map_cons, List.getD_cons_zero] at hcb
    exact hcb
  -- `evalWM (unpackWMSparse spC) mc` and `evalWM (unpackWMSparse spCL) mCL` via `mergeAllWM_sound` + `checkWMZero_sound`
  have hmk_sing : ∀ (k : Nat) (w : Int), w.natAbs < 2 ^ 44 →
      let pn := addLanePN (0, 0) (k &&& 4095) w
      pn.1 < 2 ^ (64 * 2 ^ 12) ∧ pn.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet pn.1 i < 2 ^ 44 ∧ laneGet pn.2 i < 2 ^ 44 := fun k w hw => by
    have hi4 : k &&& 4095 < 2 ^ 12 := by rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    obtain ⟨h0, hdiff⟩ := addLanePN_spec (pnBounded_zero 1 (by decide)) hi4 hw (by decide)
    refine ⟨h0.1, h0.2.1, fun i hi => ?_⟩
    have hd := hdiff i hi
    have hlo0 : laneGet 0 i = 0 := by simp [laneGet]
    simp only [hlo0, Nat.cast_zero, sub_self, zero_add] at hd
    by_cases hnn : 0 ≤ w
    · have hp2 : (addLanePN (0, 0) (k &&& 4095) w).2 = 0 := by unfold addLanePN; rw [ite_eq_left hnn]
      rw [hp2, hlo0] at hd ⊢; rw [Nat.cast_zero, sub_zero] at hd
      refine ⟨by split_ifs at hd <;> (clear * - hd hw; omega), by decide⟩
    · have hp1 : (addLanePN (0, 0) (k &&& 4095) w).1 = 0 := by unfold addLanePN; rw [ite_eq_right hnn]
      rw [hp1, hlo0] at hd ⊢; rw [Nat.cast_zero, zero_sub] at hd
      refine ⟨by decide, by split_ifs at hd <;> (clear * - hd hw; omega)⟩
  have hn_lt : n < 64 := by
    have hnn : n * n < 4096 := hdims.2.2.2.2
    by_contra h; push Not at h; have hm := Nat.mul_le_mul h h; clear * - hm hnn; omega
  have hlen_n : ∀ s : List (Nat × List (Nat × Nat)), (unpackWMSparseNeg s).length = s.length := fun s => by
    induction s with | nil => rfl | cons e r ih => rcases e with ⟨_, _⟩; simp [unpackWMSparseNeg, ih]
  -- Evaluate `pLC` (sing on C + pairs on C×C)
  let sLC := (List.range nC).foldl (fun acc i => let w := sing.getD i 0; if w == 0 then acc else
    let k := 1 <<< i; let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc) []
  let pLC := pairs.foldl (fun acc (i, j, w) => if w != 0 && i < nC && j < nC then
    let k := (1 <<< i) ||| (1 <<< j); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc else acc) sLC
  have hfold_sC : ∀ (is : List Nat) (acc : List (Nat × Nat × Nat)),
      (∀ i ∈ is, i < nC) →
      let r := is.foldl (fun acc i => let w := sing.getD i 0; if w == 0 then acc else
        let k := 1 <<< i; let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc) acc
      r.length ≤ is.length + acc.length ∧
      (∀ e ∈ r, e ∈ acc ∨ (e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ q < 2 ^ 12, laneGet e.2.1 q < 2 ^ 44 ∧ laneGet e.2.2 q < 2 ^ 44)) ∧
      evalWM r mc = evalWM acc mc + (is.map fun i => if indV i then sing.getD i 0 else 0).sum := by
    intro is; induction is with
    | nil => intro acc _; exact ⟨by simp, fun _ h => Or.inl h, by simp⟩
    | cons i rest ih =>
        intro acc his; have hi := his i (List.mem_cons_self ..); simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hw : sing.getD i 0 = 0
        · simp only [hw, beq_self_eq_true, ↓reduceIte, ite_self, zero_add]
          obtain ⟨il, im, ie⟩ := ih acc (fun x hx => his x (List.mem_cons_of_mem _ hx))
          exact ⟨Nat.le_trans il (by rw [List.length_cons, Nat.succ_add]; exact Nat.le_succ _), im, ie⟩
        · have hwf : (sing.getD i 0 == 0) = false := beq_false_of_ne hw; simp only [hwf, Bool.false_eq_true, ↓reduceIte]
          have hwb := hsing_get i (by dsimp only [n]; omega)
          have hm := hmk_sing (1 <<< i) (sing.getD i 0) hwb
          have hev := evalWM_single_addLane (1 <<< i) hwb mc
          simp only [evalWM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_bit_iff, hbit_mc i hi] at hev
          obtain ⟨il, im, ie⟩ := ih _ (fun x hx => his x (List.mem_cons_of_mem _ hx))
          refine ⟨Nat.le_trans il (by rw [List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]),
            fun e he => (im e he).elim (fun h => (List.mem_cons.mp h).elim (fun h' => h' ▸ Or.inr hm) Or.inl) Or.inr, ?_⟩
          rw [ie]; simp only [evalWM, List.map_cons, List.sum_cons, hev]; ring
  have hfold_pC : ∀ (ps : List (Nat × Nat × Int)) (acc : List (Nat × Nat × Nat)),
      (∀ q ∈ ps, q.2.2.natAbs < 2 ^ 44) →
      let r := ps.foldl (fun acc (i, j, w) => if w != 0 && i < nC && j < nC then
        let k := (1 <<< i) ||| (1 <<< j); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc else acc) acc
      r.length ≤ ps.length + acc.length ∧
      (∀ e ∈ r, e ∈ acc ∨ (e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ q < 2 ^ 12, laneGet e.2.1 q < 2 ^ 44 ∧ laneGet e.2.2 q < 2 ^ 44)) ∧
      evalWM r mc = evalWM acc mc + (ps.map fun (i, j, w) => if w != 0 && decide (i < nC) && decide (j < nC) then if indV i && indV j then w else 0 else 0).sum := by
    intro ps; induction ps with
    | nil => intro acc _; exact ⟨by simp, fun _ h => Or.inl h, by simp⟩
    | cons q rest ih =>
        rcases q with ⟨i, j, w⟩; intro acc hps; have hwb := hps (i, j, w) (List.mem_cons_self ..)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hc : w != 0 && decide (i < nC) && decide (j < nC)
        · simp only [hc, ↓reduceIte]; have hc' := hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          have hm := hmk_sing ((1 <<< i) ||| (1 <<< j)) w hwb
          have hev := evalWM_single_addLane ((1 <<< i) ||| (1 <<< j)) hwb mc
          simp only [evalWM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_two_bits_iff, hbit_mc i hc'.1.2, hbit_mc j hc'.2] at hev
          obtain ⟨il, im, ie⟩ := ih _ (fun x hx => hps x (List.mem_cons_of_mem _ hx))
          refine ⟨Nat.le_trans il (by rw [List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]),
            fun e he => (im e he).elim (fun h => (List.mem_cons.mp h).elim (fun h' => h' ▸ Or.inr hm) Or.inl) Or.inr, ?_⟩
          rw [ie]; simp only [evalWM, List.map_cons, List.sum_cons, hev]; ring
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_add]
          obtain ⟨il, im, ie⟩ := ih acc (fun x hx => hps x (List.mem_cons_of_mem _ hx))
          exact ⟨Nat.le_trans il (by rw [List.length_cons, Nat.succ_add]; exact Nat.le_succ _), im, ie⟩
  obtain ⟨sl1, sm1, se1⟩ := hfold_sC (List.range nC) [] (fun i hi => List.mem_range.mp hi)
  obtain ⟨pl1, pm1, pe1⟩ := hfold_pC pairs sLC hpairs_wb
  have hpLC_len : pLC.length ≤ 4096 + 64 := by
    have hpl : pairs.length < 4096 := hlens.1
    exact Nat.le_trans pl1 (Nat.add_le_add hpl.le (Nat.le_trans sl1 (by simp only [List.length_range, List.length_nil, Nat.add_zero]; dsimp only [n] at hn_lt; clear * - hn_lt; omega)))
  have hpLC_ok : ∀ e ∈ pLC, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ q < 2 ^ 12, laneGet e.2.1 q < 2 ^ 44 ∧ laneGet e.2.2 q < 2 ^ 44 :=
    fun e he => (pm1 e he).elim (fun h => (sm1 e h).elim (fun h' => by simp at h') id) id
  have hfl_s : ∀ {α : Type} (xs : List α), (xs.map fun e => [e]).flatten = xs := fun xs => by induction xs <;> simp [*]
  have hpLC_fl : (pLC.map fun e => [e]).flatten = pLC := hfl_s pLC
  have hpLC_lt : wmSumLt (2 ^ 63) pLC := wmSumLt_of_each_gen hpLC_ok (M := 2 ^ 63) (le_trans (Nat.mul_le_mul_right (2 ^ 44) hpLC_len) (by decide)) (by decide)
  obtain ⟨hmC1_c, hmC1_s⟩ := mergeAllWM_sound (pLC.map fun e => [e]) (by rw [hpLC_fl]; exact ⟨hpLC_lt.1, fun k => ⟨by have := (hpLC_lt.2 k).1; omega, by have := (hpLC_lt.2 k).2; omega⟩⟩)
  have hmC1_lt : wmSumLt (2 ^ 63) (mergeAllWM (pLC.map fun e => [e])) := ⟨hmC1_s.1, fun k => by rw [(hmC1_c k).1, (hmC1_c k).2, hpLC_fl]; exact hpLC_lt.2 k⟩
  have hspCu_lt : wmSumLt (2 ^ 63) (unpackWMSparseNeg spC) :=
    wmSumLt_of_each_gen (wmOk_of_topMask (bits := 48) (by omega) hspC_m) (M := 2 ^ 63)
      (by rw [hlen_n]; exact le_trans (Nat.mul_le_mul_right (2 ^ 48) hlens.2.1.le) (by decide)) (by decide)
  obtain ⟨hmC2_c, _⟩ := mergeAllWM_sound [mergeAllWM (pLC.map fun e => [e]), unpackWMSparseNeg spC]
    (by simpa [List.flatten_cons] using wmSumLt_add_of hmC1_lt hspCu_lt (by decide))
  have hev_spC : evalWM (unpackWMSparse spC) mc =
      ((List.range nC).map fun i => if indV i then sing.getD i 0 else 0).sum +
      (pairs.map fun (i, j, w) => if w != 0 && decide (i < nC) && decide (j < nC) then if indV i && indV j then w else 0 else 0).sum := by
    have hcf : ∀ k, wmCoeff (unpackWMSparse spC) k = wmCoeff pLC k := fun k => by
      have hz : wmCoeff (mergeAllWM [mergeAllWM (pLC.map fun e => [e]), unpackWMSparseNeg spC]) k = 0 := checkWMZero_sound _ hspC_z k
      simp only [wmCoeff, (hmC2_c k).1, (hmC2_c k).2, List.flatten_cons, List.flatten_nil, List.append_nil, wmCoeffP_append, wmCoeffN_append, (hmC1_c k).1, (hmC1_c k).2, hpLC_fl, Int.natCast_add] at hz
      have hn' := unpackWMSparseNeg_coeff spC k; simp only [wmCoeff] at hn' ⊢; clear * - hz hn'; omega
    rw [evalWM_eq_of_wmCoeff_eq hcf mc, pe1, se1]; simp [evalWM]
  -- Evaluate `pLCL` (sing on L + pairs on L×L, C×L, L×C)
  let sLCL := (List.range nL).foldl (fun acc j => let w := sing.getD (nC + j) 0; if w == 0 then acc else
    let k := 1 <<< findIdx lOrd j; let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc) []
  let pLCL := pairs.foldl (fun acc (i, j, w) =>
    if w == 0 then acc
    else if nC ≤ i && i < nC + nL && nC ≤ j && j < nC + nL then
      let k := (1 <<< findIdx lOrd (i - nC)) ||| (1 <<< findIdx lOrd (j - nC)); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc
    else if i < nC && nC ≤ j && j < nC + nL then
      let k := (1 <<< (i + nL)) ||| (1 <<< findIdx lOrd (j - nC)); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc
    else if nC ≤ i && i < nC + nL && j < nC then
      let k := (1 <<< (j + nL)) ||| (1 <<< findIdx lOrd (i - nC)); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc
    else acc) sLCL
  let isL : Nat → Bool := fun v => decide (nC ≤ v) && decide (v < nC + nL)
  let isR : Nat → Bool := fun v => decide (nC + nL ≤ v)
  let isCL : Nat → Nat → Bool := fun i j => (isL i && isL j) || (decide (i < nC) && isL j) || (isL i && decide (j < nC))
  let isCR : Nat → Nat → Bool := fun i j => (isR i && isR j) || (decide (i < nC) && isR j) || (isR i && decide (j < nC))
  have hfold_sCL : ∀ (js : List Nat) (acc : List (Nat × Nat × Nat)),
      (∀ j ∈ js, j < nL) →
      let r := js.foldl (fun acc j => let w := sing.getD (nC + j) 0; if w == 0 then acc else
        let k := 1 <<< findIdx lOrd j; let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc) acc
      r.length ≤ js.length + acc.length ∧
      (∀ e ∈ r, e ∈ acc ∨ (e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ q < 2 ^ 12, laneGet e.2.1 q < 2 ^ 44 ∧ laneGet e.2.2 q < 2 ^ 44)) ∧
      ∀ useR : Bool,
        evalWM r (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml) =
        evalWM acc (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml) +
        (js.map fun j => if indV (if useR then sym (nC + j) else nC + j) then sing.getD (nC + j) 0 else 0).sum := by
    intro js; induction js with
    | nil => intro acc _; exact ⟨by simp, fun _ h => Or.inl h, fun _ => by simp⟩
    | cons j rest ih =>
        intro acc hjs; have hj := hjs j (List.mem_cons_self ..); simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hw : sing.getD (nC + j) 0 = 0
        · simp only [hw, beq_self_eq_true, ↓reduceIte]
          obtain ⟨il, im, ie⟩ := ih acc (fun x hx => hjs x (List.mem_cons_of_mem _ hx))
          exact ⟨Nat.le_trans il (by rw [List.length_cons, Nat.succ_add]; exact Nat.le_succ _), im, fun useR => by rw [ie useR]; simp only [ite_self, zero_add]⟩
        · have hwf : (sing.getD (nC + j) 0 == 0) = false := beq_false_of_ne hw; simp only [hwf, Bool.false_eq_true, ↓reduceIte]
          have hwb := hsing_get (nC + j) (by dsimp only [n]; omega)
          obtain ⟨il, im, ie⟩ := ih _ (fun x hx => hjs x (List.mem_cons_of_mem _ hx))
          refine ⟨Nat.le_trans il (by rw [List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]),
            fun e he => (im e he).elim (fun h => (List.mem_cons.mp h).elim (fun h' => h' ▸ Or.inr (hmk_sing _ _ hwb)) Or.inl) Or.inr, fun useR => ?_⟩
          have hb := hbit_CL useR (nC + j) (by omega); simp only [show ¬ nC + j < nC by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hb
          have hev := evalWM_single_addLane (1 <<< findIdx lOrd j) hwb (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml)
          simp only [evalWM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_bit_iff, hb] at hev
          rw [ie useR]; simp only [evalWM, List.map_cons, List.sum_cons, hev]; ring
  have hfold_pCL : ∀ (ps : List (Nat × Nat × Int)) (acc : List (Nat × Nat × Nat)),
      (∀ q ∈ ps, q.2.2.natAbs < 2 ^ 44) →
      let r := ps.foldl (fun acc (i, j, w) =>
        if w == 0 then acc
        else if nC ≤ i && i < nC + nL && nC ≤ j && j < nC + nL then
          let k := (1 <<< findIdx lOrd (i - nC)) ||| (1 <<< findIdx lOrd (j - nC)); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc
        else if i < nC && nC ≤ j && j < nC + nL then
          let k := (1 <<< (i + nL)) ||| (1 <<< findIdx lOrd (j - nC)); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc
        else if nC ≤ i && i < nC + nL && j < nC then
          let k := (1 <<< (j + nL)) ||| (1 <<< findIdx lOrd (i - nC)); let pn := addLanePN (0, 0) (k &&& 4095) w; (k >>> 12, pn.1, pn.2) :: acc
        else acc) acc
      r.length ≤ ps.length + acc.length ∧
      (∀ e ∈ r, e ∈ acc ∨ (e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ q < 2 ^ 12, laneGet e.2.1 q < 2 ^ 44 ∧ laneGet e.2.2 q < 2 ^ 44)) ∧
      ∀ useR : Bool,
        evalWM r (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml) =
        evalWM acc (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml) +
        (ps.map fun (i, j, w) => if w != 0 && isCL i j then
          if indV (if useR then sym i else i) && indV (if useR then sym j else j) then w else 0 else 0).sum := by
    intro ps; induction ps with
    | nil => intro acc _; exact ⟨by simp, fun _ h => Or.inl h, fun _ => by simp⟩
    | cons q rest ih =>
        rcases q with ⟨i, j, w⟩; intro acc hps; have hwb := hps (i, j, w) (List.mem_cons_self ..)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hw : w = 0
        · subst hw; simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, zero_add]
          obtain ⟨il, im, ie⟩ := ih acc (fun x hx => hps x (List.mem_cons_of_mem _ hx))
          exact ⟨Nat.le_trans il (by rw [List.length_cons, Nat.succ_add]; exact Nat.le_succ _), im, ie⟩
        · have hwf : (w == 0) = false := beq_false_of_ne hw; have hwt : (w != 0) = true := bne_iff_ne.mpr hw
          simp only [hwf, Bool.false_eq_true, ↓reduceIte, hwt, Bool.true_and]
          by_cases hll : decide (nC ≤ i) && decide (i < nC + nL) && decide (nC ≤ j) && decide (j < nC + nL)
          · have h1 := hll; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            have his : isCL i j = true := by simp [isCL, isL, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2]
            simp only [hll, ↓reduceIte, his]
            obtain ⟨il, im, ie⟩ := ih _ (fun x hx => hps x (List.mem_cons_of_mem _ hx))
            refine ⟨Nat.le_trans il (by rw [List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]),
              fun e he => (im e he).elim (fun h => (List.mem_cons.mp h).elim (fun h' => h' ▸ Or.inr (hmk_sing _ _ hwb)) Or.inl) Or.inr, fun useR => ?_⟩
            have bi := hbit_CL useR i h1.1.1.2; rw [ite_eq_right (show ¬ i < nC by omega)] at bi
            have bj := hbit_CL useR j h1.2; rw [ite_eq_right (show ¬ j < nC by omega)] at bj
            have hev := evalWM_single_addLane ((1 <<< findIdx lOrd (i - nC)) ||| (1 <<< findIdx lOrd (j - nC))) hwb (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml)
            simp only [evalWM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_two_bits_iff, bi, bj] at hev
            rw [ie useR]; simp only [evalWM, List.map_cons, List.sum_cons, hev]; ring
          · by_cases hcl : decide (i < nC) && decide (nC ≤ j) && decide (j < nC + nL)
            · have h1 := hcl; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
              have his : isCL i j = true := by simp [isCL, isL, h1.1.1, h1.1.2, h1.2]
              simp only [hll, hcl, Bool.false_eq_true, ↓reduceIte, his]
              obtain ⟨il, im, ie⟩ := ih _ (fun x hx => hps x (List.mem_cons_of_mem _ hx))
              refine ⟨Nat.le_trans il (by rw [List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]),
                fun e he => (im e he).elim (fun h => (List.mem_cons.mp h).elim (fun h' => h' ▸ Or.inr (hmk_sing _ _ hwb)) Or.inl) Or.inr, fun useR => ?_⟩
              have bi := hbit_CL useR i (by omega); rw [ite_eq_left h1.1.1] at bi
              have bj := hbit_CL useR j h1.2; rw [ite_eq_right (show ¬ j < nC by omega)] at bj
              have hev := evalWM_single_addLane ((1 <<< (i + nL)) ||| (1 <<< findIdx lOrd (j - nC))) hwb (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml)
              simp only [evalWM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_two_bits_iff, bi, bj] at hev
              rw [ie useR]; simp only [evalWM, List.map_cons, List.sum_cons, hev]; ring
            · by_cases hlc : decide (nC ≤ i) && decide (i < nC + nL) && decide (j < nC)
              · have h1 := hlc; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                have his : isCL i j = true := by simp [isCL, isL, h1.1.1, h1.1.2, h1.2]
                simp only [hll, hcl, hlc, Bool.false_eq_true, ↓reduceIte, his]
                obtain ⟨il, im, ie⟩ := ih _ (fun x hx => hps x (List.mem_cons_of_mem _ hx))
                refine ⟨Nat.le_trans il (by rw [List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]),
                  fun e he => (im e he).elim (fun h => (List.mem_cons.mp h).elim (fun h' => h' ▸ Or.inr (hmk_sing _ _ hwb)) Or.inl) Or.inr, fun useR => ?_⟩
                have bi := hbit_CL useR i h1.1.2; rw [ite_eq_right (show ¬ i < nC by omega)] at bi
                have bj := hbit_CL useR j (by omega); rw [ite_eq_left h1.2] at bj
                have hev := evalWM_single_addLane ((1 <<< (j + nL)) ||| (1 <<< findIdx lOrd (i - nC))) hwb (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml)
                simp only [evalWM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_two_bits_iff, bi, bj, Bool.and_comm] at hev
                rw [ie useR]; simp only [evalWM, List.map_cons, List.sum_cons, hev]; ring
              · have his : isCL i j = false := Bool.eq_false_iff.mpr fun hc => by
                  simp only [isCL, isL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
                  rcases hc with (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨h1, ⟨h2, h3⟩⟩) | ⟨⟨h1, h2⟩, h3⟩
                  · exact hll (by simp [h1, h2, h3, h4])
                  · exact hcl (by simp [h1, h2, h3])
                  · exact hlc (by simp [h1, h2, h3])
                simp only [hll, hcl, hlc, Bool.false_eq_true, ↓reduceIte, his, zero_add]
                obtain ⟨il, im, ie⟩ := ih acc (fun x hx => hps x (List.mem_cons_of_mem _ hx))
                exact ⟨Nat.le_trans il (by rw [List.length_cons, Nat.succ_add]; exact Nat.le_succ _), im, ie⟩
  obtain ⟨sl2, sm2, se2⟩ := hfold_sCL (List.range nL) [] (fun j hj => List.mem_range.mp hj)
  obtain ⟨pl2, pm2, pe2⟩ := hfold_pCL pairs sLCL hpairs_wb
  have hpLCL_len : pLCL.length ≤ 4096 + 64 := by
    have hpl : pairs.length < 4096 := hlens.1
    exact Nat.le_trans pl2 (Nat.add_le_add hpl.le (Nat.le_trans sl2 (by simp only [List.length_range, List.length_nil, Nat.add_zero]; dsimp only [n] at hn_lt; clear * - hn_lt; omega)))
  have hpLCL_ok : ∀ e ∈ pLCL, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ q < 2 ^ 12, laneGet e.2.1 q < 2 ^ 44 ∧ laneGet e.2.2 q < 2 ^ 44 :=
    fun e he => (pm2 e he).elim (fun h => (sm2 e h).elim (fun h' => by simp at h') id) id
  have hpLCL_fl : (pLCL.map fun e => [e]).flatten = pLCL := hfl_s pLCL
  have hpLCL_lt : wmSumLt (2 ^ 63) pLCL := wmSumLt_of_each_gen hpLCL_ok (M := 2 ^ 63) (le_trans (Nat.mul_le_mul_right (2 ^ 44) hpLCL_len) (by decide)) (by decide)
  obtain ⟨hmCL1_c, hmCL1_s⟩ := mergeAllWM_sound (pLCL.map fun e => [e]) (by rw [hpLCL_fl]; exact ⟨hpLCL_lt.1, fun k => ⟨by have := (hpLCL_lt.2 k).1; omega, by have := (hpLCL_lt.2 k).2; omega⟩⟩)
  have hmCL1_lt : wmSumLt (2 ^ 63) (mergeAllWM (pLCL.map fun e => [e])) := ⟨hmCL1_s.1, fun k => by rw [(hmCL1_c k).1, (hmCL1_c k).2, hpLCL_fl]; exact hpLCL_lt.2 k⟩
  have hspCLu_lt : wmSumLt (2 ^ 63) (unpackWMSparseNeg spCL) :=
    wmSumLt_of_each_gen (wmOk_of_topMask (bits := 48) (by omega) hspCL_m) (M := 2 ^ 63)
      (by rw [hlen_n]; exact le_trans (Nat.mul_le_mul_right (2 ^ 48) hlens.2.2.le) (by decide)) (by decide)
  obtain ⟨hmCL2_c, _⟩ := mergeAllWM_sound [mergeAllWM (pLCL.map fun e => [e]), unpackWMSparseNeg spCL]
    (by simpa [List.flatten_cons] using wmSumLt_add_of hmCL1_lt hspCLu_lt (by decide))
  have hev_spCL : ∀ useR : Bool,
      evalWM (unpackWMSparse spCL) (if useR then (smc <<< nL) ||| mr else (mc <<< nL) ||| ml) =
      ((List.range nL).map fun j => if indV (if useR then sym (nC + j) else nC + j) then sing.getD (nC + j) 0 else 0).sum +
      (pairs.map fun (i, j, w) => if w != 0 && isCL i j then
        if indV (if useR then sym i else i) && indV (if useR then sym j else j) then w else 0 else 0).sum := fun useR => by
    have hcf : ∀ k, wmCoeff (unpackWMSparse spCL) k = wmCoeff pLCL k := fun k => by
      have hz : wmCoeff (mergeAllWM [mergeAllWM (pLCL.map fun e => [e]), unpackWMSparseNeg spCL]) k = 0 := checkWMZero_sound _ hspCL_z k
      simp only [wmCoeff, (hmCL2_c k).1, (hmCL2_c k).2, List.flatten_cons, List.flatten_nil, List.append_nil, wmCoeffP_append, wmCoeffN_append, (hmCL1_c k).1, (hmCL1_c k).2, hpLCL_fl, Int.natCast_add] at hz
      have hn' := unpackWMSparseNeg_coeff spCL k; simp only [wmCoeff] at hn' ⊢; clear * - hz hn'; omega
    rw [evalWM_eq_of_wmCoeff_eq hcf, pe2 useR, se2 useR]; simp [evalWM]
  -- Match mirrored CL pairs to CR pairs via `hnp_eq` (`normPairsPN id = normPairsPN sym`)
  have hnp1 := normPairs_fold_spec n hdims.2.2.2.2 id pairs (0, 0) 1 (pnBounded_zero 1 (by decide)) (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 44) hlens.1.le) 1) (by decide)) fun q hq => by
    have h1 := hpairs_ok q hq; have h2 := hpairs_wb q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    rcases h1 with hw | ⟨h1a, _⟩; exact Or.inl hw; exact Or.inr ⟨h1a.2.1, h1a.2.2, h2⟩
  have hnp2 := normPairs_fold_spec n hdims.2.2.2.2 sym pairs (0, 0) 1 (pnBounded_zero 1 (by decide)) (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 44) hlens.1.le) 1) (by decide)) fun q hq => by
    have h1 := hpairs_ok q hq; have h2 := hpairs_wb q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    rcases h1 with hw | ⟨h1a, _⟩; exact Or.inl hw; exact Or.inr ⟨hsym_lt _ h1a.2.1, hsym_lt _ h1a.2.2, h2⟩
  have hnp_diff : ∀ u < n, ∀ v < n,
      (pairs.map fun (i, j, w) => if w != 0 && (if i ≤ j then i else j) * n + (if i ≤ j then j else i) == u * n + v then w else 0).sum =
      (pairs.map fun (i, j, w) => if w != 0 && (if sym i ≤ sym j then sym i else sym j) * n + (if sym i ≤ sym j then sym j else sym i) == u * n + v then w else 0).sum := fun u hu v hv => by
    have hidx : u * n + v < 2 ^ 12 := by have := Nat.mul_le_mul_right n hu; rw [Nat.succ_mul] at this; have hnn : n * n < 4096 := hdims.2.2.2.2; clear * - this hv hnn; omega
    have hpl : pairs.length < 4096 := hlens.1
    have ha1 := laneGet_add_no_carry (2 ^ 12) _ _ hnp1.1.1 hnp2.1.2.1 (fun k hk => by have a := (hnp1.1.2.2 k hk).1; have b := (hnp2.1.2.2 k hk).2; clear * - a b hpl; omega)
    have ha2 := laneGet_add_no_carry (2 ^ 12) _ _ hnp1.1.2.1 hnp2.1.1 (fun k hk => by have a := (hnp1.1.2.2 k hk).2; have b := (hnp2.1.2.2 k hk).1; clear * - a b hpl; omega)
    set p1 := pairs.foldl (fun pn (i, j, w) => if w == 0 then pn else let a := id i; let b := id j; addLanePN pn ((if a ≤ b then a else b) * n + (if a ≤ b then b else a)) w) (0, 0)
    set p2 := pairs.foldl (fun pn (i, j, w) => if w == 0 then pn else let a := sym i; let b := sym j; addLanePN pn ((if a ≤ b then a else b) * n + (if a ≤ b then b else a)) w) (0, 0)
    have hlane : laneGet (p1.1 + p2.2) (u * n + v) = laneGet (p1.2 + p2.1) (u * n + v) := congrArg (fun z => laneGet z (u * n + v)) hnp_eq
    have ha1' : laneGet (p1.1 + p2.2) (u * n + v) = laneGet p1.1 (u * n + v) + laneGet p2.2 (u * n + v) := ha1.2 _ hidx
    have ha2' : laneGet (p1.2 + p2.1) (u * n + v) = laneGet p1.2 (u * n + v) + laneGet p2.1 (u * n + v) := ha2.2 _ hidx
    rw [ha1', ha2'] at hlane
    have d1 : (laneGet p1.1 (u * n + v) : Int) - (laneGet p1.2 (u * n + v) : Int) =
        (pairs.map fun (i, j, w) => if w != 0 && (if i ≤ j then i else j) * n + (if i ≤ j then j else i) == u * n + v then w else 0).sum := by
      have d := hnp1.2 (u * n + v) hidx; simp only [laneGet, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_self, zero_add] at d; exact d
    have d2 : (laneGet p2.1 (u * n + v) : Int) - (laneGet p2.2 (u * n + v) : Int) =
        (pairs.map fun (i, j, w) => if w != 0 && (if sym i ≤ sym j then sym i else sym j) * n + (if sym i ≤ sym j then sym j else sym i) == u * n + v then w else 0).sum := by
      have d := hnp2.2 (u * n + v) hidx; simp only [laneGet, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_self, zero_add] at d; exact d
    clear * - hlane d1 d2; omega
  have hcl_cr :
      (pairs.map fun (i, j, w) => if w != 0 && isCL i j then if indV (sym i) && indV (sym j) then w else 0 else 0).sum =
      (pairs.map fun (i, j, w) => if w != 0 && isCR i j then if indV i && indV j then w else 0 else 0).sum := by
    let g : Nat × Nat → Int := fun uv => if isR uv.1 || isR uv.2 then if indV uv.1 && indV uv.2 then 1 else 0 else 0
    have hgrp : ∀ (f : Nat → Nat) (isK : Nat → Nat → Bool),
        (∀ v < n, f v < n) →
        (∀ i j, i < n → j < n → (i < nC ∨ j < nC ∨ (isL i && isL j) ∨ (isR i && isR j)) →
          (isK i j = true ↔ (isR (f i) || isR (f j)) = true)) →
        (pairs.map fun (i, j, w) => if w != 0 && isK i j then if indV (f i) && indV (f j) then w else 0 else 0).sum =
        ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
          (if isR u || isR v then if indV u && indV v then 1 else 0 else 0 : Int) *
          (pairs.map fun (i, j, w) => if w != 0 && (if f i ≤ f j then f i else f j) * n + (if f i ≤ f j then f j else f i) == u * n + v then w else 0).sum := by
      intro f isK hfn his
      have hswap : ∀ (ps : List (Nat × Nat × Int)), (∀ q ∈ ps, q ∈ pairs) →
          (ps.map fun (i, j, w) => if w != 0 && isK i j then if indV (f i) && indV (f j) then w else 0 else 0).sum =
          ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
            (if isR u || isR v then if indV u && indV v then 1 else 0 else 0 : Int) *
            (ps.map fun (i, j, w) => if w != 0 && (if f i ≤ f j then f i else f j) * n + (if f i ≤ f j then f j else f i) == u * n + v then w else 0).sum := by
        intro ps; induction ps with
        | nil => intro _; simp
        | cons q r ih =>
            rcases q with ⟨i, j, w⟩; intro hps
            simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))]
            congr 1; by_cases hw : w = 0
            · subst hw; simp
            · have hwt : (w != 0) = true := bne_iff_ne.mpr hw; simp only [hwt, Bool.true_and]
              have hpo := hpairs_ok (i, j, w) (hps _ (List.mem_cons_self ..))
              simp only [beq_false_of_ne hw, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hpo
              have hfi : f i < n := hfn i hpo.1.2.1; have hfj : f j < n := hfn j hpo.1.2.2
              have hnomix : i < nC ∨ j < nC ∨ (isL i && isL j) = true ∨ (isR i && isR j) = true := by
                have hnm : ∀ b : Bool, (!b) = true → b = false := fun b hb => by cases b; rfl; exact absurd hb Bool.false_ne_true
                have hnf := hnm _ hpo.2
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnf
                simp only [isL, isR, Bool.and_eq_true, decide_eq_true_eq]
                clear * - hnf; omega
              set u0 := if f i ≤ f j then f i else f j; set v0 := if f i ≤ f j then f j else f i
              have hu0 : u0 < n := by dsimp only [u0]; split_ifs <;> omega
              have hv0 : v0 < n := by dsimp only [v0]; split_ifs <;> omega
              have huniq : ∀ u v, u < n → v < n → (u0 * n + v0 = u * n + v ↔ u = u0 ∧ v = v0) := fun u v _ hv => by
                constructor
                · intro h
                  have hd := congrArg (· / n) h
                  rw [Nat.mul_comm u0 n, Nat.mul_comm u n, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv0, Nat.div_eq_of_lt hv, Nat.add_zero, Nat.add_zero] at hd
                  have hm := congrArg (· % n) h
                  rw [Nat.mul_comm u0 n, Nat.mul_comm u n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hv0, Nat.mod_eq_of_lt hv] at hm
                  exact ⟨hd.symm, hm.symm⟩
                · rintro ⟨rfl, rfl⟩; rfl
              rw [Finset.sum_eq_single u0 (fun u hu hne => Finset.sum_eq_zero fun v hv => by
                    have : (u0 * n + v0 == u * n + v) = false := beq_false_of_ne (fun h => hne ((huniq u v (Finset.mem_range.mp hu) (Finset.mem_range.mp hv)).mp h).1)
                    simp [this]) (fun h => absurd (Finset.mem_range.mpr hu0) h)]
              rw [Finset.sum_eq_single v0 (fun v hv hne => by
                    have : (u0 * n + v0 == u0 * n + v) = false := beq_false_of_ne (fun h => hne ((huniq u0 v hu0 (Finset.mem_range.mp hv)).mp h).2)
                    simp [this]) (fun h => absurd (Finset.mem_range.mpr hv0) h)]
              simp only [beq_self_eq_true, ↓reduceIte]
              have hcomm1 : (isR u0 || isR v0) = (isR (f i) || isR (f j)) := by dsimp only [u0, v0]; split_ifs; rfl; exact Bool.or_comm _ _
              have hcomm2 : (indV u0 && indV v0) = (indV (f i) && indV (f j)) := by dsimp only [u0, v0]; split_ifs; rfl; exact Bool.and_comm _ _
              have hk_eq : isK i j = (isR (f i) || isR (f j)) := Bool.eq_iff_iff.mpr (his i j hpo.1.2.1 hpo.1.2.2 hnomix)
              rw [hcomm1, hcomm2, hk_eq]; split_ifs <;> ring
      exact hswap pairs (fun _ h => h)
    have hsym_isR : ∀ v < n, isR (sym v) = isL v := fun v hv => by
      dsimp only [isR, isL, sym, applySym]
      split_ifs with h1 h2
      · have h1' : symC.getD v 0 < nC := (hsym v h1).1; simp only [show ¬ nC + nL ≤ symC.getD v 0 by omega, show ¬ nC ≤ v by omega, decide_false, Bool.false_and]
      · simp [show nC + nL ≤ v + nL by omega, show nC ≤ v by omega, h2]
      · simp [show ¬ nC + nL ≤ v - nL by omega, h2]
    rw [hgrp sym isCL hsym_lt (fun i j hi hj hnm => by
          rw [hsym_isR i hi, hsym_isR j hj]; simp only [isCL, isL, isR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnm ⊢; omega),
        hgrp (fun x => x) isCR (fun _ h => h) (fun i j hi hj hnm => by
          simp only [isCR, isL, isR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnm ⊢; omega)]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [← hnp_diff u (Finset.mem_range.mp hu) v (Finset.mem_range.mp hv)]
  -- Combine singletons & pairs
  have hsing_tot :
      ((List.range nC).map fun i => if indV i then sing.getD i 0 else 0).sum +
      ((List.range nL).map fun j => if indV (nC + j) then sing.getD (nC + j) 0 else 0).sum +
      ((List.range nL).map fun j => if indV (sym (nC + j)) then sing.getD (nC + j) 0 else 0).sum =
      ((List.range n).map fun i => if indV i then sing.getD i 0 else 0).sum := by
    have hR : ((List.range nL).map fun j => if indV (sym (nC + j)) then sing.getD (nC + j) 0 else 0) =
        (List.range nL).map fun j => if indV (nC + nL + j) then sing.getD (nC + nL + j) 0 else 0 :=
      List.map_congr_left fun j hj => by
        rw [List.mem_range] at hj
        have hsv : sym (nC + j) = nC + nL + j := by dsimp only [sym, applySym]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        have hss : sing.getD (sym (nC + j)) 0 = sing.getD (nC + j) 0 := beq_iff_eq.mp (hsing_sym (nC + j) (List.mem_range.mpr (by omega)))
        rw [hsv] at hss ⊢; rw [hss]
    rw [hR]
    have hsplit : ∀ (a b : Nat) (g : Nat → Int),
        ((List.range (a + b)).map g).sum = ((List.range a).map g).sum + ((List.range b).map fun j => g (a + j)).sum := fun a b g => by
      rw [List.range_add, List.map_append, List.sum_append, List.map_map]; rfl
    dsimp only [n]; rw [hsplit (nC + nL) nL, hsplit nC nL]
  have hpairs_tot :
      (pairs.map fun (i, j, w) => if w != 0 && decide (i < nC) && decide (j < nC) then if indV i && indV j then w else 0 else 0).sum +
      (pairs.map fun (i, j, w) => if w != 0 && isCL i j then if indV i && indV j then w else 0 else 0).sum +
      (pairs.map fun (i, j, w) => if w != 0 && isCR i j then if indV i && indV j then w else 0 else 0).sum =
      (pairs.map fun (i, j, w) => if w != 0 then if indV i && indV j then w else 0 else 0).sum := by
    have haux : ∀ (ps : List (Nat × Nat × Int)), (∀ q ∈ ps, q ∈ pairs) →
        (ps.map fun (i, j, w) => if w != 0 && decide (i < nC) && decide (j < nC) then if indV i && indV j then w else 0 else 0).sum +
        (ps.map fun (i, j, w) => if w != 0 && isCL i j then if indV i && indV j then w else 0 else 0).sum +
        (ps.map fun (i, j, w) => if w != 0 && isCR i j then if indV i && indV j then w else 0 else 0).sum =
        (ps.map fun (i, j, w) => if w != 0 then if indV i && indV j then w else 0 else 0).sum := by
      intro ps; induction ps with
      | nil => intro _; simp
      | cons q r ih =>
          rcases q with ⟨i, j, w⟩; intro hps
          simp only [List.map_cons, List.sum_cons]
          have ihr := ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))
          by_cases hw : w = 0
          · subst hw; simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]; exact ihr
          · have hpo := hpairs_ok (i, j, w) (hps _ (List.mem_cons_self ..))
            simp only [beq_false_of_ne hw, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hpo
            have hwt : (w != 0) = true := bne_iff_ne.mpr hw
            simp only [hwt, Bool.true_and]
            have hpart : (decide (i < nC) && decide (j < nC)) = true ∧ isCL i j = false ∧ isCR i j = false ∨
                (decide (i < nC) && decide (j < nC)) = false ∧ isCL i j = true ∧ isCR i j = false ∨
                (decide (i < nC) && decide (j < nC)) = false ∧ isCL i j = false ∧ isCR i j = true := by
              have hnm : ∀ b : Bool, (!b) = true → b = false := fun b hb => by cases b; rfl; exact absurd hb Bool.false_ne_true
              have hnf := hnm _ hpo.2
              simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnf
              simp only [isCL, isCR, isL, isR, Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
              clear * - hnf; omega
            rcases hpart with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, zero_add] at ihr ⊢ <;> (clear * - ihr; omega)
    exact haux pairs (fun _ h => h)
  have hspCL_L := hev_spCL false; simp only [Bool.false_eq_true, ↓reduceIte] at hspCL_L
  have hspCL_R := hev_spCL true; simp only [↓reduceIte] at hspCL_R
  change ((evalWM (unpackWMSparse spC) mc + evalWM (unpackWMSparse spCL) ((mc <<< nL) ||| ml) +
    evalWM (unpackWMSparse spCL) ((smc <<< nL) ||| mr) : Int) : ℝ) = _
  rw [hev_spC, hspCL_L, hspCL_R]
  have hcomb_int :
      (((List.range nC).map fun i => if indV i then sing.getD i 0 else 0).sum +
       (pairs.map fun (i, j, w) => if w != 0 && decide (i < nC) && decide (j < nC) then if indV i && indV j then w else 0 else 0).sum) +
      (((List.range nL).map fun j => if indV (nC + j) then sing.getD (nC + j) 0 else 0).sum +
       (pairs.map fun (i, j, w) => if w != 0 && isCL i j then if indV i && indV j then w else 0 else 0).sum) +
      (((List.range nL).map fun j => if indV (sym (nC + j)) then sing.getD (nC + j) 0 else 0).sum +
       (pairs.map fun (i, j, w) => if w != 0 && isCL i j then if indV (sym i) && indV (sym j) then w else 0 else 0).sum) =
      ((List.range n).map fun i => if indV i then sing.getD i 0 else 0).sum +
      (pairs.map fun (i, j, w) => if w != 0 then if indV i && indV j then w else 0 else 0).sum := by clear * - hsing_tot hpairs_tot hcl_cr; linarith
  rw [hcomb_int, Int.cast_add]; unfold evalPatItems spItemsOf
  rw [List.map_append, List.sum_append, hclen]; congr 1
  · have hcs : ∀ l : List Int, Int.cast (R := ℝ) l.sum = (l.map Int.cast).sum := fun l => by induction l <;> simp [*]
    rw [hcs, List.map_map, List.map_map]; apply congrArg List.sum; refine List.map_congr_left fun i _ => ?_
    dsimp only [Function.comp_apply, patInd, indV, cs]
    simp only [List.mem_singleton, forall_eq]
    by_cases h : rigid2 t θ refl (ptV2 ((probeCoords p).getD i (0,0,0,0))) ∈ S'
    · simp only [h, decide_true, ↓reduceIte, mul_one]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
  · have hp_ev : ∀ (ps : List (Nat × Nat × Int)),
        Int.cast (R := ℝ) (ps.map fun (i, j, w) => if w != 0 then if indV i && indV j then w else 0 else 0).sum =
        ((ps.filterMap fun (i, j, w) => if w == 0 then none else some ((w : ℝ), [ptV2 (cs.getD i (0,0,0,0)), ptV2 (cs.getD j (0,0,0,0))])).map
          fun it => it.1 * patInd S' it.2 t θ refl).sum := fun ps => by
      induction ps with
      | nil => simp
      | cons q r ih =>
          rcases q with ⟨i, j, w⟩; simp only [List.map_cons, List.sum_cons, Int.cast_add, List.filterMap_cons]
          by_cases hw : w = 0
          · subst hw
            simp only [beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_add]
            exact ih
          · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.mpr hw, List.map_cons, List.sum_cons, ih]
            congr 1; simp only [patInd, indV, List.mem_cons, List.not_mem_nil, or_false]
            by_cases h1 : rigid2 t θ refl (ptV2 (cs.getD i (0,0,0,0))) ∈ S' <;>
            by_cases h2 : rigid2 t θ refl (ptV2 (cs.getD j (0,0,0,0))) ∈ S' <;> simp
    exact hp_ev pairs

end C100a
