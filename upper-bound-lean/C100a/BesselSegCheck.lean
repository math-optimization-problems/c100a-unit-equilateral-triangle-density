module

public import C100a.BesselTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open Set

private lemma risingEven_one_mul : ∀ k : Nat, risingEven 1 k * 2 ^ k * k.factorial = (2 * k).factorial
  | 0 => rfl
  | k + 1 => by
      have ih := risingEven_one_mul k
      calc risingEven 1 (k + 1) * 2 ^ (k + 1) * (k + 1).factorial
          = (2 * k + 1 + 1) * ((2 * k + 1) * (risingEven 1 k * 2 ^ k * k.factorial)) := by
              simp only [risingEven, Nat.pow_succ, Nat.factorial_succ]; ring
        _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by rw [ih]
        _ = (2 * (k + 1)).factorial := by
              rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]

private lemma risingEven_three_mul : ∀ k : Nat, risingEven 3 k * 2 ^ k * k.factorial = (2 * k + 1).factorial
  | 0 => rfl
  | k + 1 => by
      have ih := risingEven_three_mul k
      calc risingEven 3 (k + 1) * 2 ^ (k + 1) * (k + 1).factorial
          = (2 * k + 2 + 1) * ((2 * k + 1 + 1) * (risingEven 3 k * 2 ^ k * k.factorial)) := by
              simp only [risingEven, Nat.pow_succ, Nat.factorial_succ]; ring
        _ = (2 * k + 2 + 1) * ((2 * k + 1 + 1) * (2 * k + 1).factorial) := by rw [ih]
        _ = (2 * (k + 1) + 1).factorial := by
              rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
              simp only [Nat.factorial_succ]

private lemma cosSum_eq_sb1 (n : Nat) (x : ℝ) :
    cosSum n x = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((x ^ 2 / 2) ^ k / ((k.factorial : ℝ) * (risingEven 1 k : ℝ))) := by
  unfold cosSum
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : ((2 * k).factorial : ℝ) = (risingEven 1 k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    exact_mod_cast (risingEven_one_mul k).symm
  rw [hfac, div_pow, ← pow_mul]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hr : (risingEven 1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (risingEven_pos (by decide) k).ne'
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hf, hr, h2]

private lemma sinSum_eq_sb3 (n : Nat) (x : ℝ) :
    sinSum n x = x * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((x ^ 2 / 2) ^ k / ((k.factorial : ℝ) * (risingEven 3 k : ℝ))) := by
  unfold sinSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : ((2 * k + 1).factorial : ℝ) = (risingEven 3 k : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    exact_mod_cast (risingEven_three_mul k).symm
  rw [hfac, pow_succ, div_pow, ← pow_mul]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hr : (risingEven 3 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (risingEven_pos (by decide) k).ne'
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hf, hr, h2]

private lemma sb_summable {d : Nat} (hd : 0 < d) (x : ℝ) :
    Summable (fun k : Nat => (-1 : ℝ) ^ k * ((x ^ 2 / 2) ^ k / ((k.factorial : ℝ) * (risingEven d k : ℝ)))) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2 / 2)) fun k => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (by positivity)]
  have hr1 : (1 : ℝ) ≤ (risingEven d k : ℝ) := by exact_mod_cast risingEven_pos hd k
  have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact div_le_div_of_nonneg_left (by positivity) hf (le_mul_of_one_le_right hf.le hr1)

private lemma cos_eq_sphericalBessel_one {x : ℝ} (hx : 0 ≤ x) : Real.cos x = sphericalBessel 1 x := by
  have hs := (sb_summable (by decide : 0 < 1) x).hasSum
  have ht := hs.tendsto_sum_nat
  have hodd : Filter.Tendsto (fun k => cosSum (2 * k + 1) x) Filter.atTop (nhds (sphericalBessel 1 x)) := by
    simp_rw [cosSum_eq_sb1]
    exact ht.comp (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k + 1) Filter.tendsto_id)
  have heven : Filter.Tendsto (fun k => cosSum (2 * k + 2) x) Filter.atTop (nhds (sphericalBessel 1 x)) := by
    simp_rw [cosSum_eq_sb1]
    exact ht.comp (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k + 2) Filter.tendsto_id)
  exact le_antisymm
    (ge_of_tendsto' hodd fun k => (trig_alternating_bounds k x hx).1)
    (le_of_tendsto' heven fun k => (trig_alternating_bounds k x hx).2.2.1)

private lemma sin_eq_mul_sphericalBessel_three {x : ℝ} (hx : 0 ≤ x) : Real.sin x = x * sphericalBessel 3 x := by
  have hs := (sb_summable (by decide : 0 < 3) x).hasSum
  have ht := hs.tendsto_sum_nat.const_mul x
  have hodd : Filter.Tendsto (fun k => sinSum (2 * k + 1) x) Filter.atTop (nhds (x * sphericalBessel 3 x)) := by
    simp_rw [sinSum_eq_sb3]
    exact ht.comp (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k + 1) Filter.tendsto_id)
  have heven : Filter.Tendsto (fun k => sinSum (2 * k + 2) x) Filter.atTop (nhds (x * sphericalBessel 3 x)) := by
    simp_rw [sinSum_eq_sb3]
    exact ht.comp (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k + 2) Filter.tendsto_id)
  exact le_antisymm
    (ge_of_tendsto' hodd fun k => (trig_alternating_bounds k x hx).2.1)
    (le_of_tendsto' heven fun k => (trig_alternating_bounds k x hx).2.2.2)

private lemma piHalf_sound : (⟨aPiLit, bPiLit⟩ : FixedIv).contains bochBase (Real.pi / 2) := by
  have hpi := piIvLit_sound
  have heq : piIvLit = ⟨2 * aPiLit, 2 * bPiLit⟩ := by decide
  rw [heq] at hpi
  unfold FixedIv.contains fixedVal at hpi ⊢
  dsimp only [] at hpi ⊢
  push_cast at hpi
  rw [mul_div_assoc, mul_div_assoc] at hpi
  constructor <;> linarith

def cosSinSmallFast (u : FixedIv) : FixedIv × FixedIv :=
  if sphericalBesselTailOk bochBase 1 6 u && sphericalBesselTailOk bochBase 3 6 u then
    (sphericalBesselIvFast bochBase 1 6 u, u.mul bochBase (sphericalBesselIvFast bochBase 3 6 u))
  else (cosNonnegIv bochBase 10 u, sinNonnegIv bochBase 10 u)

private lemma cosSinSmallFast_sound {u : FixedIv} {t : ℝ} (ht : 0 ≤ t) (hu : u.contains bochBase t) :
    (cosSinSmallFast u).1.contains bochBase (Real.cos t) ∧
    (cosSinSmallFast u).2.contains bochBase (Real.sin t) := by
  unfold cosSinSmallFast
  split_ifs with hok
  · rcases Bool.and_eq_true _ _ |>.mp hok with ⟨h1, h3⟩
    exact ⟨by rw [cos_eq_sphericalBessel_one ht]; exact sphericalBesselIvFast_sound h1 hu,
           by rw [sin_eq_mul_sphericalBessel_three ht]; exact FixedIv.mul_sound bochBase_pos hu (sphericalBesselIvFast_sound h3 hu)⟩
  · exact ⟨cosNonnegIv_sound bochBase_pos ht hu, sinNonnegIv_sound bochBase_pos ht hu⟩

def cosSinFastIv (zIv : FixedIv) : FixedIv × FixedIv :=
  let q : Nat := zIv.lo.toNat / twoPiIvLit.hi.toNat
  let r : FixedIv := ⟨zIv.lo - (q : Int) * twoPiIvLit.hi, zIv.hi - (q : Int) * twoPiIvLit.lo⟩
  if piIvLit.hi ≤ r.lo then
    let r2 : FixedIv := ⟨r.lo - piIvLit.hi, r.hi - piIvLit.lo⟩
    if bPiLit ≤ r2.lo then
      let r3 : FixedIv := ⟨r2.lo - bPiLit, r2.hi - aPiLit⟩
      let cs := cosSinSmallFast r3
      (cs.2, cs.1.neg)
    else
      let cs := cosSinSmallFast r2
      (cs.1.neg, cs.2.neg)
  else if bPiLit ≤ r.lo then
    let r2 : FixedIv := ⟨r.lo - bPiLit, r.hi - aPiLit⟩
    let cs := cosSinSmallFast r2
    (cs.2.neg, cs.1)
  else
    cosSinSmallFast r

theorem cosSinFastIv_sound {zIv : FixedIv} {z : ℝ}
    (hnn : 0 ≤ zIv.lo) (hz : zIv.contains bochBase z) :
    (cosSinFastIv zIv).1.contains bochBase (Real.cos z) ∧
    (cosSinFastIv zIv).2.contains bochBase (Real.sin z) := by
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have h2pi := twoPiIvLit_sound
  have hpi := piIvLit_sound
  have hph := piHalf_sound
  have h2pi_hi_pos : 0 < twoPiIvLit.hi := by decide
  set q : Nat := zIv.lo.toNat / twoPiIvLit.hi.toNat
  set r : FixedIv := ⟨zIv.lo - (q : Int) * twoPiIvLit.hi, zIv.hi - (q : Int) * twoPiIvLit.lo⟩
  have hr_lo_nn : 0 ≤ r.lo := by
    have hmulZ : (q : Int) * (twoPiIvLit.hi.toNat : Int) ≤ (zIv.lo.toNat : Int) :=
      by exact_mod_cast Nat.div_mul_le_self zIv.lo.toNat twoPiIvLit.hi.toNat
    rw [Int.toNat_of_nonneg h2pi_hi_pos.le, Int.toNat_of_nonneg hnn] at hmulZ
    dsimp only [r]; linarith
  have hr_cont : r.contains bochBase (z - (q : ℝ) * (2 * Real.pi)) := by
    unfold FixedIv.contains fixedVal at hz h2pi ⊢; dsimp only [r]
    have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    constructor <;> [ (push_cast; rw [sub_div, mul_div_assoc]; nlinarith [hz.1, h2pi.2]);
                      (push_cast; rw [sub_div, mul_div_assoc]; nlinarith [hz.2, h2pi.1]) ]
  have hrv_nn : 0 ≤ z - (q : ℝ) * (2 * Real.pi) :=
    le_trans (div_nonneg (by exact_mod_cast hr_lo_nn) hbr.le) hr_cont.1
  have hcos_p : Real.cos z = Real.cos (z - (q : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using (Real.cos_sub_nat_mul_two_pi z q).symm
  have hsin_p : Real.sin z = Real.sin (z - (q : ℝ) * (2 * Real.pi)) := by
    simpa [mul_comm] using (Real.sin_sub_nat_mul_two_pi z q).symm
  unfold cosSinFastIv; dsimp only []
  split_ifs with h1 h2 h3
  · have hr2_c := FixedIv.sub_sound hr_cont hpi
    have hr3_c := FixedIv.sub_sound hr2_c hph
    have hr3_nn : 0 ≤ z - (q : ℝ) * (2 * Real.pi) - Real.pi - Real.pi / 2 :=
      le_trans (div_nonneg (by exact_mod_cast (by linarith : (0 : Int) ≤ r.lo - piIvLit.hi - bPiLit)) hbr.le) hr3_c.1
    have hcs := cosSinSmallFast_sound hr3_nn hr3_c
    rw [hcos_p, hsin_p,
      show Real.cos (z - (q : ℝ) * (2 * Real.pi)) = Real.sin (z - (q : ℝ) * (2 * Real.pi) - Real.pi - Real.pi / 2) by
        rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi, neg_neg],
      show Real.sin (z - (q : ℝ) * (2 * Real.pi)) = -Real.cos (z - (q : ℝ) * (2 * Real.pi) - Real.pi - Real.pi / 2) by
        rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi, neg_neg]]
    exact ⟨hcs.2, FixedIv.neg_sound hcs.1⟩
  · have hr2_c := FixedIv.sub_sound hr_cont hpi
    have hr2_nn : 0 ≤ z - (q : ℝ) * (2 * Real.pi) - Real.pi :=
      le_trans (div_nonneg (by exact_mod_cast (by linarith : (0 : Int) ≤ r.lo - piIvLit.hi)) hbr.le) hr2_c.1
    have hcs := cosSinSmallFast_sound hr2_nn hr2_c
    rw [hcos_p, hsin_p,
      show Real.cos (z - (q : ℝ) * (2 * Real.pi)) = -Real.cos (z - (q : ℝ) * (2 * Real.pi) - Real.pi) by
        rw [Real.cos_sub_pi, neg_neg],
      show Real.sin (z - (q : ℝ) * (2 * Real.pi)) = -Real.sin (z - (q : ℝ) * (2 * Real.pi) - Real.pi) by
        rw [Real.sin_sub_pi, neg_neg]]
    exact ⟨FixedIv.neg_sound hcs.1, FixedIv.neg_sound hcs.2⟩
  · have hr2_c := FixedIv.sub_sound hr_cont hph
    have hr2_nn : 0 ≤ z - (q : ℝ) * (2 * Real.pi) - Real.pi / 2 :=
      le_trans (div_nonneg (by exact_mod_cast (by linarith : (0 : Int) ≤ r.lo - bPiLit)) hbr.le) hr2_c.1
    have hcs := cosSinSmallFast_sound hr2_nn hr2_c
    rw [hcos_p, hsin_p,
      show Real.cos (z - (q : ℝ) * (2 * Real.pi)) = -Real.sin (z - (q : ℝ) * (2 * Real.pi) - Real.pi / 2) by
        rw [Real.sin_sub_pi_div_two, neg_neg],
      show Real.sin (z - (q : ℝ) * (2 * Real.pi)) = Real.cos (z - (q : ℝ) * (2 * Real.pi) - Real.pi / 2) by
        rw [Real.cos_sub_pi_div_two]]
    exact ⟨FixedIv.neg_sound hcs.2, hcs.1⟩
  · rw [hcos_p, hsin_p]; exact cosSinSmallFast_sound hrv_nn hr_cont

def scaledJ0Iv (N : Nat) (z : FixedIv) : FixedIv :=
  let zLoHi : Int := z.lo * (bochHiScale : Int)
  let ptRes := (sphericalBesselIvFast bochBaseHi 2 N ⟨zLoHi, zLoHi⟩).divNat bochHiScale
  ptRes.widen (z.hi - z.lo)

def scaledJ0DerivIv (N : Nat) (z : FixedIv) : FixedIv :=
  let zLoHi : Int := z.lo * (bochHiScale : Int)
  let s4 := (sphericalBesselIvFast bochBaseHi 4 N ⟨zLoHi, zLoHi⟩).divNat bochHiScale
  let ptRes := (((FixedIv.point z.lo).divNat 2).neg).mul bochBase s4
  ptRes.widen (z.hi - z.lo)

def j0EvalIv (coarse : Bool) (z : FixedIv) : FixedIv :=
  if z.hi ≤ 10 * (bochBase : Int) then sphericalBesselIvFast bochBase 2 24 z
  else if z.hi ≤ 20 * (bochBase : Int) then sphericalBesselIvFast bochBase 2 42 z
  else if z.hi ≤ 31 * (bochBase : Int) then sphericalBesselIvFast bochBase 2 64 z
  else if !coarse && decide (z.hi ≤ 62 * (bochBase : Int)) then scaledJ0Iv 110 z
  else if !coarse && decide (z.hi ≤ 96 * (bochBase : Int)) then scaledJ0Iv 162 z
  else
    let sq := z.sqrtNonneg bochBase
    if 0 < sq.lo then
      let cs := cosSinFastIv z
      let invZ := z.invPos bochBase
      let inv8Z := invZ.divNat 8
      let invZ2 := invZ.sqr bochBase
      let invZ3 := invZ2.mul bochBase invZ
      let invSqZ := sq.invPos bochBase
      let cCos := a1_30Lit.sub (b1_30Lit.mul bochBase inv8Z)
      let cSin := b1_30Lit.add (a1_30Lit.mul bochBase inv8Z)
      let uApp := (cCos.mul bochBase cs.1).add (cSin.mul bochBase cs.2)
      let eTerm1 := (c283Lit.mul bochBase ((FixedIv.ofInt bochBase 1).add inv8Z)).mul bochBase e1Lit
      let eTerm2 := (((FixedIv.ofInt bochBase 5).mul bochBase mBoundLit).divNat 64).mul bochBase invZ2
      let eTerm3 := (mBoundLit.divNat 128).mul bochBase invZ3
      let errNum := (eTerm1.add eTerm2).add eTerm3
      (uApp.widen errNum.hi).mul bochBase invSqZ
    else ⟨-(bochBase : Int), (bochBase : Int)⟩

def j0DerivEvalIv (coarse : Bool) (z : FixedIv) : FixedIv :=
  if z.hi ≤ 10 * (bochBase : Int) then
    ((z.divNat 2).neg).mul bochBase (sphericalBesselIvFast bochBase 4 24 z)
  else if z.hi ≤ 20 * (bochBase : Int) then
    ((z.divNat 2).neg).mul bochBase (sphericalBesselIvFast bochBase 4 42 z)
  else if z.hi ≤ 31 * (bochBase : Int) then
    ((z.divNat 2).neg).mul bochBase (sphericalBesselIvFast bochBase 4 64 z)
  else if !coarse && decide (z.hi ≤ 62 * (bochBase : Int)) then
    scaledJ0DerivIv 110 z
  else if !coarse && decide (z.hi ≤ 96 * (bochBase : Int)) then
    scaledJ0DerivIv 162 z
  else
    let sq := z.sqrtNonneg bochBase
    if 0 < sq.lo then
      let cs := cosSinFastIv z
      let invZ := z.invPos bochBase
      let invZ2 := invZ.sqr bochBase
      let invSqZ := sq.invPos bochBase
      let vApp := (a1_30Lit.neg.mul bochBase cs.2).add (b1_30Lit.mul bochBase cs.1)
      let eTerm1 := c283Lit.mul bochBase e1Lit
      let eTerm2 := (((FixedIv.ofInt bochBase 3).mul bochBase mBoundLit).divNat 8).mul bochBase invZ
      let eTerm3 := (mBoundLit.divNat 16).mul bochBase invZ2
      let errNum := (eTerm1.add eTerm2).add eTerm3
      (vApp.widen errNum.hi).mul bochBase invSqZ
    else ⟨-(bochBase : Int), (bochBase : Int)⟩

def evalGIv (coarse : Bool) (xiInt : Int) : FixedIv :=
  let xIv := FixedIv.point xiInt
  (List.zip radIvLits cInIvLits).foldl
    (fun acc p => acc.add (p.2.mul bochBase (j0EvalIv coarse (p.1.mul bochBase xIv)))) c0IvLit

def evalGDerivIv (coarse : Bool) (xiInt : Int) : FixedIv :=
  let xIv := FixedIv.point xiInt
  (List.zip radIvLits crIvLits).foldl
    (fun acc p => acc.add (p.2.mul bochBase (j0DerivEvalIv coarse (p.1.mul bochBase xIv))))
    (FixedIv.ofInt bochBase 0)

def localLipHi (aInt : Int) : Int :=
  let aIv := FixedIv.point aInt
  ((List.zip radIvLits crIvLits).foldl (fun acc p =>
    let acr := max (-p.2.lo) p.2.hi
    let zIv := p.1.mul bochBase aIv
    let ub : Int :=
      if 30 * (bochBase : Int) ≤ zIv.lo then
        let inv2z := (zIv.invPos bochBase).divNat 2
        let j1b := ((FixedIv.ofInt bochBase 1).add inv2z).mul bochBase
          (mBoundLit.mul bochBase ((zIv.sqrtNonneg bochBase).invPos bochBase))
        min (bochBase : Int) j1b.hi
      else (bochBase : Int)
    acc.add ((FixedIv.point acr).mul bochBase (FixedIv.point ub)))
    (FixedIv.ofInt bochBase 0)).hi

def checkZReadyVal (coarse : Bool) (z : FixedIv) : Bool :=
  decide (0 ≤ z.lo) &&
  if z.hi ≤ 10 * (bochBase : Int) then sphericalBesselTailOk bochBase 2 24 z
  else if z.hi ≤ 20 * (bochBase : Int) then sphericalBesselTailOk bochBase 2 42 z
  else if z.hi ≤ 31 * (bochBase : Int) then sphericalBesselTailOk bochBase 2 64 z
  else if !coarse && decide (z.hi ≤ 62 * (bochBase : Int)) then
    let zh : FixedIv := ⟨z.lo * (bochHiScale : Int), z.lo * (bochHiScale : Int)⟩
    decide (z.lo ≤ z.hi) && sphericalBesselTailOk bochBaseHi 2 110 zh
  else if !coarse && decide (z.hi ≤ 96 * (bochBase : Int)) then
    let zh : FixedIv := ⟨z.lo * (bochHiScale : Int), z.lo * (bochHiScale : Int)⟩
    decide (z.lo ≤ z.hi) && sphericalBesselTailOk bochBaseHi 2 162 zh
  else decide (30 * (bochBase : Int) ≤ z.lo)

def checkZReadyDeriv (coarse : Bool) (z : FixedIv) : Bool :=
  decide (0 ≤ z.lo) &&
  if z.hi ≤ 10 * (bochBase : Int) then sphericalBesselTailOk bochBase 4 24 z
  else if z.hi ≤ 20 * (bochBase : Int) then sphericalBesselTailOk bochBase 4 42 z
  else if z.hi ≤ 31 * (bochBase : Int) then sphericalBesselTailOk bochBase 4 64 z
  else if !coarse && decide (z.hi ≤ 62 * (bochBase : Int)) then
    let zh : FixedIv := ⟨z.lo * (bochHiScale : Int), z.lo * (bochHiScale : Int)⟩
    decide (z.lo ≤ z.hi) && sphericalBesselTailOk bochBaseHi 4 110 zh
  else if !coarse && decide (z.hi ≤ 96 * (bochBase : Int)) then
    let zh : FixedIv := ⟨z.lo * (bochHiScale : Int), z.lo * (bochHiScale : Int)⟩
    decide (z.lo ≤ z.hi) && sphericalBesselTailOk bochBaseHi 4 162 zh
  else decide (30 * (bochBase : Int) ≤ z.lo)

def checkOneBochSegMode (coarse : Bool) (ga gb : Int) : Bool :=
  decide (0 ≤ ga ∧ ga ≤ gb ∧ (ga + gb) % 2 = 0) &&
  let a := ga * gridStep
  let mid := ((ga + gb) / 2) * gridStep
  let hw := ((gb - ga) / 2) * gridStep
  let mIv := FixedIv.point mid
  let aIv := FixedIv.point a
  (radIvLits.all fun ri =>
    checkZReadyVal coarse (ri.mul bochBase mIv) &&
    let za := ri.mul bochBase aIv
    decide (0 ≤ za.lo) &&
    (if 30 * (bochBase : Int) ≤ za.lo then decide (0 < (za.sqrtNonneg bochBase).lo) else true)) &&
  let gm := evalGIv coarse mid
  let lip := localLipHi a
  if 0 ≤ gm.lo - ((FixedIv.point lip).mul bochBase (FixedIv.point hw)).hi then true
  else
    (radIvLits.all fun ri => checkZReadyDeriv coarse (ri.mul bochBase mIv)) &&
    let gp := evalGDerivIv coarse mid
    let gpAbs := max (-gp.lo) gp.hi
    let t1 := ((FixedIv.point gpAbs).mul bochBase (FixedIv.point hw)).hi
    let t2 := (l2HalfLit.mul bochBase ((FixedIv.point hw).sqr bochBase)).hi
    decide (0 ≤ gm.lo - t1 - t2)

def checkLipReady (a : Int) : Bool :=
  decide (0 ≤ a) &&
  let aIv := FixedIv.point a
  radIvLits.all fun ri =>
    let za := ri.mul bochBase aIv
    decide (0 ≤ za.lo) &&
    (if 30 * (bochBase : Int) ≤ za.lo then decide (0 < (za.sqrtNonneg bochBase).lo) else true)

def checkOneBochSegLip (coarse : Bool) (lip ga gb : Int) : Bool :=
  decide (0 ≤ ga ∧ ga ≤ gb ∧ (ga + gb) % 2 = 0) &&
  let mid := ((ga + gb) / 2) * gridStep
  let hw := ((gb - ga) / 2) * gridStep
  let mIv := FixedIv.point mid
  (radIvLits.all fun ri => checkZReadyVal coarse (ri.mul bochBase mIv)) &&
  let gm := evalGIv coarse mid
  if 0 ≤ gm.lo - ((FixedIv.point lip).mul bochBase (FixedIv.point hw)).hi then true
  else
    (radIvLits.all fun ri => checkZReadyDeriv coarse (ri.mul bochBase mIv)) &&
    let gp := evalGDerivIv coarse mid
    let gpAbs := max (-gp.lo) gp.hi
    let t1 := ((FixedIv.point gpAbs).mul bochBase (FixedIv.point hw)).hi
    let t2 := (l2HalfLit.mul bochBase ((FixedIv.point hw).sqr bochBase)).hi
    decide (0 ≤ gm.lo - t1 - t2)

def checkBochnerSegsLip (a0g lip : Int) : Int → Int → List (Int × Int) → Bool
  | _, _, [] => false
  | cur, hi, [(ga, gb)] =>
      decide (a0g ≤ ga ∧ ga ≤ cur ∧ hi ≤ gb) &&
      (checkOneBochSegLip true lip ga gb || checkOneBochSegLip false lip ga gb)
  | cur, hi, (ga, gb) :: c :: rest =>
      decide (a0g ≤ ga ∧ ga ≤ cur) &&
      (checkOneBochSegLip true lip ga gb || checkOneBochSegLip false lip ga gb) &&
      checkBochnerSegsLip a0g lip gb hi (c :: rest)

def checkBochnerSegs (cur hi : Int) (segs : List (Int × Int)) : Bool :=
  match segs with
  | [] => false
  | (ga0, _) :: _ =>
      let a0 := ga0 * gridStep
      checkLipReady a0 && checkBochnerSegsLip ga0 (localLipHi a0) cur hi segs


private theorem e1Lit_sound :
    e1Lit.contains bochBase (((7980 : ℝ) / 10000) * (5 / (64 * (30 : ℝ) ^ 2) + 1 / (192 * (30 : ℝ) ^ 3))) := by
  have heq : e1Lit = mBoundLit.mul bochBase ((FixedIv.ofRat bochBase 5 57600).add (FixedIv.ofRat bochBase 1 5184000)) := by
    rfl
  rw [heq]
  have hm : mBoundLit.contains bochBase ((7980 : ℝ) / 10000) := by
    rw [← tables_eq.2.2.2.2.1]; exact FixedIv.ofRat_sound bochBase_pos 7980 (q := 10000) (by decide)
  have h1 : (FixedIv.ofRat bochBase 5 57600).contains bochBase (5 / (64 * (30 : ℝ) ^ 2)) := by
    have := FixedIv.ofRat_sound bochBase_pos 5 (q := 57600) (by decide)
    convert this using 1; norm_num
  have h2 : (FixedIv.ofRat bochBase 1 5184000).contains bochBase (1 / (192 * (30 : ℝ) ^ 3)) := by
    have := FixedIv.ofRat_sound bochBase_pos 1 (q := 5184000) (by decide)
    convert this using 1; norm_num
  exact FixedIv.mul_sound bochBase_pos hm (FixedIv.add_sound h1 h2)

private lemma bochHiScale_pos : 0 < bochHiScale := by decide
private lemma bochBaseHi_eq : bochBaseHi = bochBase * bochHiScale := by decide

private lemma downscale_contains {iv : FixedIv} {y : ℝ} (h : iv.contains bochBaseHi y) :
    (iv.divNat bochHiScale).contains bochBase y := by
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have hkr : (0 : ℝ) < (bochHiScale : ℝ) := Nat.cast_pos.mpr bochHiScale_pos
  have hbh : (bochBaseHi : ℝ) = (bochBase : ℝ) * (bochHiScale : ℝ) := by
    exact_mod_cast bochBaseHi_eq
  rcases h with ⟨hlo, hhi⟩
  unfold FixedIv.contains FixedIv.divNat
  unfold fixedVal at hlo hhi ⊢
  rw [hbh] at hlo hhi
  constructor
  · calc (floorDivNat iv.lo bochHiScale : ℝ) / (bochBase : ℝ)
        ≤ ((iv.lo : ℝ) / (bochHiScale : ℝ)) / (bochBase : ℝ) :=
          div_le_div_of_nonneg_right (floorDivNat_le iv.lo bochHiScale_pos) hbr.le
      _ = (iv.lo : ℝ) / ((bochBase : ℝ) * (bochHiScale : ℝ)) := by ring
      _ ≤ y := hlo
  · calc y ≤ (iv.hi : ℝ) / ((bochBase : ℝ) * (bochHiScale : ℝ)) := hhi
      _ = ((iv.hi : ℝ) / (bochHiScale : ℝ)) / (bochBase : ℝ) := by ring
      _ ≤ (ceilDivNat iv.hi bochHiScale : ℝ) / (bochBase : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat iv.hi bochHiScale_pos) hbr.le

private lemma upscale_point_contains (n : Int) :
    (⟨n * (bochHiScale : Int), n * (bochHiScale : Int)⟩ : FixedIv).contains bochBaseHi (fixedVal bochBase n) := by
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have hkr : (0 : ℝ) < (bochHiScale : ℝ) := Nat.cast_pos.mpr bochHiScale_pos
  have hbh : (bochBaseHi : ℝ) = (bochBase : ℝ) * (bochHiScale : ℝ) := by
    exact_mod_cast bochBaseHi_eq
  unfold FixedIv.contains fixedVal
  rw [hbh]; push_cast
  have heq : (n : ℝ) * (bochHiScale : ℝ) / ((bochBase : ℝ) * (bochHiScale : ℝ)) = (n : ℝ) / (bochBase : ℝ) := by
    field_simp [hbr.ne', hkr.ne']
  rw [heq]; exact ⟨le_refl _, le_refl _⟩

private lemma abs_sub_le_of_deriv_le_one {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f') (hbd : ∀ t, |f' t| ≤ 1) :
    |f b - f a| ≤ b - a := by
  have h1 := le_of_deriv_nonneg_ftc hab
    (fun t _ => by convert (hd t).fun_add (hasDerivAt_id' t) using 1)
    (by fun_prop : Continuous (fun t => f' t + 1)).continuousOn
    (fun t _ => by linarith [(abs_le.mp (hbd t)).1])
  have h2 := le_of_deriv_nonpos_ftc hab
    (fun t _ => by convert (hd t).fun_sub (hasDerivAt_id' t) using 1)
    (by fun_prop : Continuous (fun t => f' t - 1)).continuousOn
    (fun t _ => by linarith [(abs_le.mp (hbd t)).2])
  rw [abs_le]; constructor <;> linarith

private lemma scaledJ0Iv_sound {N : Nat} {zIv : FixedIv} {z : ℝ}
    (hok : sphericalBesselTailOk bochBaseHi 2 N ⟨zIv.lo * (bochHiScale : Int), zIv.lo * (bochHiScale : Int)⟩ = true)
    (hz : zIv.contains bochBase z) :
    (scaledJ0Iv N zIv).contains bochBase (besselJ0 z) := by
  have hpt : ((sphericalBesselIvFast bochBaseHi 2 N ⟨zIv.lo * (bochHiScale : Int), zIv.lo * (bochHiScale : Int)⟩).divNat bochHiScale).contains
      bochBase (besselJ0 (fixedVal bochBase zIv.lo)) := by
    rw [besselJ0_eq_sphericalBessel_two]
    exact downscale_contains (sphericalBesselIvFast_sound hok (upscale_point_contains zIv.lo))
  have hdiff : |besselJ0 z - besselJ0 (fixedVal bochBase zIv.lo)| ≤ fixedVal bochBase (zIv.hi - zIv.lo) := by
    have h1 := abs_sub_le_of_deriv_le_one hz.1 hasDerivAt_besselJ0 continuous_besselJ0Deriv abs_besselJ0Deriv_le_one
    have h2 : z - fixedVal bochBase zIv.lo ≤ fixedVal bochBase (zIv.hi - zIv.lo) := by
      have hz2 := hz.2
      unfold fixedVal at hz2 ⊢; rw [Int.cast_sub, sub_div]; linarith
    exact le_trans h1 h2
  have hw := FixedIv.widen_sound hpt hdiff
  have hrew : besselJ0 (fixedVal bochBase zIv.lo) + (besselJ0 z - besselJ0 (fixedVal bochBase zIv.lo)) = besselJ0 z := by ring
  simpa [scaledJ0Iv, hrew] using hw

private lemma scaledJ0DerivIv_sound {N : Nat} {zIv : FixedIv} {z : ℝ}
    (hok : sphericalBesselTailOk bochBaseHi 4 N ⟨zIv.lo * (bochHiScale : Int), zIv.lo * (bochHiScale : Int)⟩ = true)
    (hz : zIv.contains bochBase z) :
    (scaledJ0DerivIv N zIv).contains bochBase (besselJ0Deriv z) := by
  have hs4 : ((sphericalBesselIvFast bochBaseHi 4 N ⟨zIv.lo * (bochHiScale : Int), zIv.lo * (bochHiScale : Int)⟩).divNat bochHiScale).contains
      bochBase (sphericalBessel 4 (fixedVal bochBase zIv.lo)) :=
    downscale_contains (sphericalBesselIvFast_sound hok (upscale_point_contains zIv.lo))
  have hpt : ((((FixedIv.point zIv.lo).divNat 2).neg).mul bochBase
      ((sphericalBesselIvFast bochBaseHi 4 N ⟨zIv.lo * (bochHiScale : Int), zIv.lo * (bochHiScale : Int)⟩).divNat bochHiScale)).contains
      bochBase (besselJ0Deriv (fixedVal bochBase zIv.lo)) := by
    rw [besselJ0Deriv_eq_sphericalBessel_four]
    exact FixedIv.mul_sound bochBase_pos
      (FixedIv.neg_sound (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 2) (FixedIv.point_sound bochBase zIv.lo))) hs4
  have hcont2 : Continuous besselJ0Deriv2 := by
    unfold besselJ0Deriv2
    exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 (2 * Real.pi))
  have hdiff : |besselJ0Deriv z - besselJ0Deriv (fixedVal bochBase zIv.lo)| ≤ fixedVal bochBase (zIv.hi - zIv.lo) := by
    have h1 := abs_sub_le_of_deriv_le_one hz.1 hasDerivAt_besselJ0Deriv hcont2 (fun t => by linarith [abs_besselJ0Deriv2_le_half t])
    have h2 : z - fixedVal bochBase zIv.lo ≤ fixedVal bochBase (zIv.hi - zIv.lo) := by
      have hz2 := hz.2
      unfold fixedVal at hz2 ⊢; rw [Int.cast_sub, sub_div]; linarith
    exact le_trans h1 h2
  have hw := FixedIv.widen_sound hpt hdiff
  have hrew : besselJ0Deriv (fixedVal bochBase zIv.lo) + (besselJ0Deriv z - besselJ0Deriv (fixedVal bochBase zIv.lo)) = besselJ0Deriv z := by ring
  simpa [scaledJ0DerivIv, hrew] using hw

theorem j0EvalIv_sound {coarse : Bool} {zIv : FixedIv} {z : ℝ}
    (hok : checkZReadyVal coarse zIv = true) (hz : zIv.contains bochBase z) :
    (j0EvalIv coarse zIv).contains bochBase (besselJ0 z) := by
  unfold checkZReadyVal at hok
  rcases Bool.and_eq_true _ _ |>.mp hok with ⟨hnn, hbr_ok⟩
  replace hnn : 0 ≤ zIv.lo := of_decide_eq_true hnn
  unfold j0EvalIv
  split_ifs with h10 h20 h31 h62 h96
  · simp only [h10, ↓reduceIte] at hbr_ok
    rw [besselJ0_eq_sphericalBessel_two]; exact sphericalBesselIvFast_sound hbr_ok hz
  · simp only [h10, h20, ↓reduceIte] at hbr_ok
    rw [besselJ0_eq_sphericalBessel_two]; exact sphericalBesselIvFast_sound hbr_ok hz
  · simp only [h10, h20, h31, ↓reduceIte] at hbr_ok
    rw [besselJ0_eq_sphericalBessel_two]; exact sphericalBesselIvFast_sound hbr_ok hz
  · simp only [h10, h20, h31, h62, ↓reduceIte, Bool.and_eq_true] at hbr_ok
    exact scaledJ0Iv_sound hbr_ok.2 hz
  · simp only [h10, h20, h31, h62, h96, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbr_ok
    exact scaledJ0Iv_sound hbr_ok.2 hz
  · simp only [h10, h20, h31, h62, h96, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr_ok
    have hz30 := hbr_ok
    have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
    dsimp only []
    split_ifs with hsq_pos
    · have hz_ge30 : (30 : ℝ) ≤ z := by
        have : (30 : ℝ) ≤ fixedVal bochBase zIv.lo := by unfold fixedVal; rw [le_div_iff₀ hbr]; exact_mod_cast hz30
        exact le_trans this hz.1
      have hz_pos : 0 < z := by linarith
      have hcs := cosSinFastIv_sound hnn hz
      have hzlo_pos : 0 < zIv.lo := by
        have hbp : 0 < (bochBase : Int) := by exact_mod_cast bochBase_pos
        omega
      have hinv := FixedIv.invPos_sound bochBase_pos hzlo_pos hz
      have hinv8 : ((zIv.invPos bochBase).divNat 8).contains bochBase (1 / (8 * z)) := by
        have h1 := FixedIv.divNat_sound bochBase_pos (by decide : 0 < 8) hinv
        convert h1 using 1; simp only [Nat.cast_ofNat, div_eq_mul_inv, mul_inv]; ring
      have hinv2 : ((zIv.invPos bochBase).sqr bochBase).contains bochBase (1 / z ^ 2) := by
        have h1 := FixedIv.sqr_sound bochBase_pos hinv
        convert h1 using 1; field_simp [hz_pos.ne']
      have hinv3 : (((zIv.invPos bochBase).sqr bochBase).mul bochBase (zIv.invPos bochBase)).contains bochBase (1 / z ^ 3) := by
        have h1 := FixedIv.mul_sound bochBase_pos hinv2 hinv
        convert h1 using 1; field_simp [hz_pos.ne']
      have hsq := FixedIv.sqrtNonneg_sound bochBase_pos hnn hz
      have hinvsq := FixedIv.invPos_sound bochBase_pos hsq_pos hsq
      have hab := a1_b1_30Lit_sound
      have hcCos : (a1_30Lit.sub (b1_30Lit.mul bochBase ((zIv.invPos bochBase).divNat 8))).contains bochBase
          (asympA1 30 - asympB1 30 / (8 * z)) := by
        have h1 := FixedIv.sub_sound hab.1 (FixedIv.mul_sound bochBase_pos hab.2 hinv8)
        convert h1 using 1; ring
      have hcSin : (b1_30Lit.add (a1_30Lit.mul bochBase ((zIv.invPos bochBase).divNat 8))).contains bochBase
          (asympB1 30 + asympA1 30 / (8 * z)) := by
        have h1 := FixedIv.add_sound hab.2 (FixedIv.mul_sound bochBase_pos hab.1 hinv8)
        convert h1 using 1; ring
      have huApp := FixedIv.add_sound (FixedIv.mul_sound bochBase_pos hcCos hcs.1)
        (FixedIv.mul_sound bochBase_pos hcSin hcs.2)
      have hm_iv : mBoundLit.contains bochBase ((7980 : ℝ) / 10000) := by
        rw [← tables_eq.2.2.2.2.1]; exact FixedIv.ofRat_sound bochBase_pos 7980 (q := 10000) (by decide)
      have hc283 : c283Lit.contains bochBase ((283 : ℝ) / 200) := by
        rw [← tables_eq.2.2.2.2.2]; exact FixedIv.ofRat_sound bochBase_pos 283 (q := 200) (by decide)
      have he1 := e1Lit_sound
      have het1 : ((c283Lit.mul bochBase ((FixedIv.ofInt bochBase 1).add ((zIv.invPos bochBase).divNat 8))).mul bochBase e1Lit).contains
          bochBase ((283 / 200 : ℝ) * (1 + 1 / (8 * z)) * (((7980 : ℝ) / 10000) * (5 / (64 * (30 : ℝ) ^ 2) + 1 / (192 * (30 : ℝ) ^ 3)))) :=
        FixedIv.mul_sound bochBase_pos (FixedIv.mul_sound bochBase_pos hc283
          (FixedIv.add_sound (by simpa using FixedIv.ofInt_sound bochBase_pos 1) hinv8)) he1
      have het2 : ((((FixedIv.ofInt bochBase 5).mul bochBase mBoundLit).divNat 64).mul bochBase ((zIv.invPos bochBase).sqr bochBase)).contains
          bochBase (5 * ((7980 : ℝ) / 10000) / (64 * z ^ 2)) := by
        have h1 := FixedIv.mul_sound bochBase_pos (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 64)
          (FixedIv.mul_sound bochBase_pos (by simpa using FixedIv.ofInt_sound bochBase_pos 5) hm_iv)) hinv2
        convert h1 using 1; ring
      have het3 : ((mBoundLit.divNat 128).mul bochBase (((zIv.invPos bochBase).sqr bochBase).mul bochBase (zIv.invPos bochBase))).contains
          bochBase (((7980 : ℝ) / 10000) / (128 * z ^ 3)) := by
        have h1 := FixedIv.mul_sound bochBase_pos (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 128) hm_iv) hinv3
        convert h1 using 1; ring
      have herr := FixedIv.add_sound (FixedIv.add_sound het1 het2) het3
      have habs := asymp_j0_approx_bound (z0 := 30) (z := z) (M := (7980 : ℝ) / 10000)
        (by norm_num) hz_ge30 (by norm_num) lyapunovU_30_le
      dsimp only [] at habs
      have hsq_pos_r : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
      have hmul_abs : |asympU z - ((asympA1 30 - asympB1 30 / (8 * z)) * Real.cos z +
          (asympB1 30 + asympA1 30 / (8 * z)) * Real.sin z)| ≤ fixedVal bochBase (((((c283Lit.mul bochBase
          ((FixedIv.ofInt bochBase 1).add ((zIv.invPos bochBase).divNat 8))).mul bochBase e1Lit).add
          ((((FixedIv.ofInt bochBase 5).mul bochBase mBoundLit).divNat 64).mul bochBase ((zIv.invPos bochBase).sqr bochBase))).add
          ((mBoundLit.divNat 128).mul bochBase (((zIv.invPos bochBase).sqr bochBase).mul bochBase (zIv.invPos bochBase))))).hi := by
        have hj0eq : besselJ0 z = asympU z / Real.sqrt z := by unfold asympU; field_simp [hsq_pos_r.ne']
        rw [hj0eq, ← sub_div, abs_div, abs_of_pos hsq_pos_r, div_le_div_iff_of_pos_right hsq_pos_r] at habs
        exact le_trans habs herr.2
      have hwid := FixedIv.widen_sound huApp hmul_abs
      have hrew : ((asympA1 30 - asympB1 30 / (8 * z)) * Real.cos z +
          (asympB1 30 + asympA1 30 / (8 * z)) * Real.sin z) +
          (asympU z - ((asympA1 30 - asympB1 30 / (8 * z)) * Real.cos z +
          (asympB1 30 + asympA1 30 / (8 * z)) * Real.sin z)) = asympU z := by ring
      rw [hrew] at hwid
      have hfin := FixedIv.mul_sound bochBase_pos hwid hinvsq
      have hjeq : asympU z * (Real.sqrt z)⁻¹ = besselJ0 z := by unfold asympU; field_simp [hsq_pos_r.ne']
      rwa [hjeq] at hfin
    · unfold FixedIv.contains fixedVal; dsimp only []
      rw [Int.cast_neg, Int.cast_natCast, neg_div, div_self hbr.ne']
      exact abs_le.mp (abs_besselJ0_le_one z)

theorem j0DerivEvalIv_sound {coarse : Bool} {zIv : FixedIv} {z : ℝ}
    (hok : checkZReadyDeriv coarse zIv = true) (hz : zIv.contains bochBase z) :
    (j0DerivEvalIv coarse zIv).contains bochBase (besselJ0Deriv z) := by
  unfold checkZReadyDeriv at hok
  rcases Bool.and_eq_true _ _ |>.mp hok with ⟨hnn, hbr_ok⟩
  replace hnn : 0 ≤ zIv.lo := of_decide_eq_true hnn
  unfold j0DerivEvalIv
  split_ifs with h10 h20 h31 h62 h96
  · simp only [h10, ↓reduceIte] at hbr_ok
    rw [besselJ0Deriv_eq_sphericalBessel_four]
    exact FixedIv.mul_sound bochBase_pos (FixedIv.neg_sound (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 2) hz))
      (sphericalBesselIvFast_sound hbr_ok hz)
  · simp only [h10, h20, ↓reduceIte] at hbr_ok
    rw [besselJ0Deriv_eq_sphericalBessel_four]
    exact FixedIv.mul_sound bochBase_pos (FixedIv.neg_sound (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 2) hz))
      (sphericalBesselIvFast_sound hbr_ok hz)
  · simp only [h10, h20, h31, ↓reduceIte] at hbr_ok
    rw [besselJ0Deriv_eq_sphericalBessel_four]
    exact FixedIv.mul_sound bochBase_pos (FixedIv.neg_sound (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 2) hz))
      (sphericalBesselIvFast_sound hbr_ok hz)
  · simp only [h10, h20, h31, h62, ↓reduceIte, Bool.and_eq_true] at hbr_ok
    exact scaledJ0DerivIv_sound hbr_ok.2 hz
  · simp only [h10, h20, h31, h62, h96, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbr_ok
    exact scaledJ0DerivIv_sound hbr_ok.2 hz
  · simp only [h10, h20, h31, h62, h96, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr_ok
    have hz30 := hbr_ok
    have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
    dsimp only []
    split_ifs with hsq_pos
    · have hz_ge30 : (30 : ℝ) ≤ z := by
        have : (30 : ℝ) ≤ fixedVal bochBase zIv.lo := by unfold fixedVal; rw [le_div_iff₀ hbr]; exact_mod_cast hz30
        exact le_trans this hz.1
      have hz_pos : 0 < z := by linarith
      have hsq_pos_r : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
      have hcs := cosSinFastIv_sound hnn hz
      have hzlo_pos : 0 < zIv.lo := by
        have hbp : 0 < (bochBase : Int) := by exact_mod_cast bochBase_pos
        omega
      have hinv := FixedIv.invPos_sound bochBase_pos hzlo_pos hz
      have hinv2 : ((zIv.invPos bochBase).sqr bochBase).contains bochBase (1 / z ^ 2) := by
        have h1 := FixedIv.sqr_sound bochBase_pos hinv; convert h1 using 1; field_simp [hz_pos.ne']
      have hsq := FixedIv.sqrtNonneg_sound bochBase_pos hnn hz
      have hinvsq := FixedIv.invPos_sound bochBase_pos hsq_pos hsq
      have hab := a1_b1_30Lit_sound
      have hvApp := FixedIv.add_sound (FixedIv.mul_sound bochBase_pos (FixedIv.neg_sound hab.1) hcs.2)
        (FixedIv.mul_sound bochBase_pos hab.2 hcs.1)
      have hm_iv : mBoundLit.contains bochBase ((7980 : ℝ) / 10000) := by
        rw [← tables_eq.2.2.2.2.1]; exact FixedIv.ofRat_sound bochBase_pos 7980 (q := 10000) (by decide)
      have hc283 : c283Lit.contains bochBase ((283 : ℝ) / 200) := by
        rw [← tables_eq.2.2.2.2.2]; exact FixedIv.ofRat_sound bochBase_pos 283 (q := 200) (by decide)
      have het1 := FixedIv.mul_sound bochBase_pos hc283 e1Lit_sound
      have het2 : ((((FixedIv.ofInt bochBase 3).mul bochBase mBoundLit).divNat 8).mul bochBase (zIv.invPos bochBase)).contains
          bochBase (3 * ((7980 : ℝ) / 10000) / (8 * z)) := by
        have h1 := FixedIv.mul_sound bochBase_pos (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 8)
          (FixedIv.mul_sound bochBase_pos (by simpa using FixedIv.ofInt_sound bochBase_pos 3) hm_iv)) hinv
        convert h1 using 1; simp only [Nat.cast_ofNat, div_eq_mul_inv, mul_inv]; ring
      have het3 : ((mBoundLit.divNat 16).mul bochBase ((zIv.invPos bochBase).sqr bochBase)).contains
          bochBase (((7980 : ℝ) / 10000) / (16 * z ^ 2)) := by
        have h1 := FixedIv.mul_sound bochBase_pos (FixedIv.divNat_sound bochBase_pos (by decide : 0 < 16) hm_iv) hinv2
        convert h1 using 1; ring
      have herr := FixedIv.add_sound (FixedIv.add_sound het1 het2) het3
      have habs := asymp_j0Deriv_approx_bound (z0 := 30) (z := z) (M := (7980 : ℝ) / 10000)
        (by norm_num) hz_ge30 (by norm_num) lyapunovU_30_le
      dsimp only [] at habs
      have hmul_abs : |Real.sqrt z * besselJ0Deriv z - (-asympA1 30 * Real.sin z + asympB1 30 * Real.cos z)| ≤
          fixedVal bochBase (((c283Lit.mul bochBase e1Lit).add
            ((((FixedIv.ofInt bochBase 3).mul bochBase mBoundLit).divNat 8).mul bochBase (zIv.invPos bochBase))).add
            ((mBoundLit.divNat 16).mul bochBase ((zIv.invPos bochBase).sqr bochBase))).hi := by
        have hjeq : besselJ0Deriv z = (Real.sqrt z * besselJ0Deriv z) / Real.sqrt z := by field_simp [hsq_pos_r.ne']
        rw [hjeq, ← sub_div, abs_div, abs_of_pos hsq_pos_r, div_le_div_iff_of_pos_right hsq_pos_r] at habs
        exact le_trans habs herr.2
      have hwid := FixedIv.widen_sound hvApp hmul_abs
      have hrew : (-asympA1 30 * Real.sin z + asympB1 30 * Real.cos z) +
          (Real.sqrt z * besselJ0Deriv z - (-asympA1 30 * Real.sin z + asympB1 30 * Real.cos z)) =
          Real.sqrt z * besselJ0Deriv z := by ring
      rw [hrew] at hwid
      have hfin := FixedIv.mul_sound bochBase_pos hwid hinvsq
      have hjeq : Real.sqrt z * besselJ0Deriv z * (Real.sqrt z)⁻¹ = besselJ0Deriv z := by field_simp [hsq_pos_r.ne']
      rwa [hjeq] at hfin
    · unfold FixedIv.contains fixedVal; dsimp only []
      rw [Int.cast_neg, Int.cast_natCast, neg_div, div_self hbr.ne']
      exact abs_le.mp (abs_besselJ0Deriv_le_one z)

end C100a
