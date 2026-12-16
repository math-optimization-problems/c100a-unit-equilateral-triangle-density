module

public import C100a.BesselAsymp
public import C100a.BochnerData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

def newtonSqrt : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k + 1, n, x =>
      if x == 0 then 0
      else
        let nx := (x + n / x) / 2
        if nx < x then newtonSqrt k n nx else x

def FixedIv.sqrtNonneg (base : Nat) (a : FixedIv) : FixedIv :=
  let nLo := a.lo.toNat * base
  let nHi := a.hi.toNat * base
  let gLo := if nLo == 0 then 0 else newtonSqrt 16 nLo (a.lo.toNat + base)
  let loN := if gLo * gLo ≤ nLo then gLo else 0
  let hiN :=
    if nHi ≤ loN * loN then loN
    else if nHi ≤ (loN + 1) * (loN + 1) then loN + 1
    else if nHi ≤ (loN + 2) * (loN + 2) then loN + 2
    else if nHi ≤ (loN + 3) * (loN + 3) then loN + 3
    else
      let gHi := if nHi == 0 then 0 else newtonSqrt 16 nHi (a.hi.toNat + base)
      if nHi ≤ gHi * gHi then gHi
      else if nHi ≤ (gHi + 1) * (gHi + 1) then gHi + 1 else nHi + 1
  ⟨Int.ofNat loN, Int.ofNat hiN⟩

theorem FixedIv.sqrtNonneg_sound {base : Nat} (hb : 0 < base) {a : FixedIv} {x : ℝ}
    (hnn : 0 ≤ a.lo) (hx : a.contains base x) :
    (a.sqrtNonneg base).contains base (Real.sqrt x) := by
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hle : a.lo ≤ a.hi := by
    have h1 : fixedVal base a.lo ≤ fixedVal base a.hi := le_trans hx.1 hx.2
    unfold fixedVal at h1
    exact_mod_cast (div_le_div_iff_of_pos_right hbr).mp h1
  have hhi_nn : 0 ≤ a.hi := le_trans hnn hle
  have hx_nn : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast hnn) hbr.le) hx.1
  have hloN : (a.lo.toNat : Int) = a.lo := Int.toNat_of_nonneg hnn
  have hhiN : (a.hi.toNat : Int) = a.hi := Int.toNat_of_nonneg hhi_nn
  unfold FixedIv.contains FixedIv.sqrtNonneg fixedVal
  dsimp only []
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  set nLo := a.lo.toNat * base
  set nHi := a.hi.toNat * base
  set gLo := if nLo == 0 then 0 else newtonSqrt 16 nLo (a.lo.toNat + base)
  set loN := if gLo * gLo ≤ nLo then gLo else 0
  set hiN :=
    if nHi ≤ loN * loN then loN
    else if nHi ≤ (loN + 1) * (loN + 1) then loN + 1
    else if nHi ≤ (loN + 2) * (loN + 2) then loN + 2
    else if nHi ≤ (loN + 3) * (loN + 3) then loN + 3
    else
      let gHi := if nHi == 0 then 0 else newtonSqrt 16 nHi (a.hi.toNat + base)
      if nHi ≤ gHi * gHi then gHi
      else if nHi ≤ (gHi + 1) * (gHi + 1) then gHi + 1 else nHi + 1
  constructor
  · rw [Real.le_sqrt (by positivity) hx_nn]
    have hsqN : loN * loN ≤ nLo := by
      dsimp only [loN]; split_ifs with h; exact h; simp
    have hsq : (loN : ℝ) ^ 2 ≤ (nLo : Nat) := by rw [sq]; exact_mod_cast hsqN
    have hloR : (a.lo.toNat : ℝ) = (a.lo : ℝ) := by exact_mod_cast hloN
    have h1 : ((loN : ℝ) / (base : ℝ)) ^ 2 ≤ fixedVal base a.lo := by
      unfold fixedVal
      rw [div_pow, div_le_div_iff₀ (by positivity) hbr]
      dsimp only [nLo] at hsq; push_cast at hsq; rw [hloR] at hsq; nlinarith
    exact le_trans h1 hx.1
  · rw [Real.sqrt_le_left (by positivity)]
    have hsqN : nHi ≤ hiN * hiN := by
      dsimp only [hiN]
      split_ifs <;> first | assumption | nlinarith
    have hsqR : ((nHi : Nat) : ℝ) ≤ (hiN : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hsqN
    have hhiR : (a.hi.toNat : ℝ) = (a.hi : ℝ) := by exact_mod_cast hhiN
    have h2 : fixedVal base a.hi ≤ ((hiN : ℝ) / (base : ℝ)) ^ 2 := by
      unfold fixedVal
      rw [div_pow, div_le_div_iff₀ hbr (by positivity)]
      dsimp only [nHi] at hsqR; push_cast at hsqR; rw [hhiR] at hsqR; nlinarith
    exact le_trans hx.2 h2

def omegaLoopFast (base d ulo uhi : Nat) :
    Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, _, _, tlo, thi, plo, phi, nlo, nhi => (tlo, thi, plo, phi, nlo, nhi)
  | rem + 1, k, neg, tlo, thi, plo, phi, nlo, nhi =>
      let plo' := if neg then plo else plo + tlo
      let phi' := if neg then phi else phi + thi
      let nlo' := if neg then nlo + tlo else nlo
      let nhi' := if neg then nhi + thi else nhi
      let den := base * ((k + 1) * (d + 2 * k))
      let tlo' := (tlo * ulo) / den
      let thi' := (thi * uhi + den - 1) / den
      omegaLoopFast base d ulo uhi rem (k + 1) (!neg) tlo' thi' plo' phi' nlo' nhi'

def sphericalBesselIvFast (base d N : Nat) (xIv : FixedIv) : FixedIv :=
  let uIv := (xIv.sqr base).divNat 2
  let r := omegaLoopFast base d uIv.lo.toNat uIv.hi.toNat N 0 false base base 0 0 0 0
  let rem := 2 * Int.ofNat r.2.1
  ⟨Int.ofNat r.2.2.1 - Int.ofNat r.2.2.2.2.2 - rem,
   Int.ofNat r.2.2.2.1 - Int.ofNat r.2.2.2.2.1 + rem⟩

private lemma nat_div_ceil_mul {a d : Nat} (hd : 0 < d) :
    a ≤ ((a + d - 1) / d) * d := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

private theorem omegaLoopFast_sound {base d ulo uhi : Nat} (hb : 0 < base) (hd : 0 < d) {x : ℝ}
    (hulo : (ulo : ℝ) / (base : ℝ) ≤ x ^ 2 / 2)
    (huhi : x ^ 2 / 2 ≤ (uhi : ℝ) / (base : ℝ)) :
    ∀ (steps k : Nat) (neg : Bool) (tlo thi plo phi nlo nhi : Nat),
      neg = decide (k % 2 = 1) →
      (tlo : ℝ) / (base : ℝ) ≤ omegaTermMag d k x →
      omegaTermMag d k x ≤ (thi : ℝ) / (base : ℝ) →
      ((plo : ℝ) - (nhi : ℝ)) / (base : ℝ) ≤ ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * omegaTermMag d i x →
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * omegaTermMag d i x ≤ ((phi : ℝ) - (nlo : ℝ)) / (base : ℝ) →
      let r := omegaLoopFast base d ulo uhi steps k neg tlo thi plo phi nlo nhi
      omegaTermMag d (k + steps) x ≤ (r.2.1 : ℝ) / (base : ℝ) ∧
      ((r.2.2.1 : ℝ) - (r.2.2.2.2.2 : ℝ)) / (base : ℝ) ≤ ∑ i ∈ Finset.range (k + steps), (-1 : ℝ) ^ i * omegaTermMag d i x ∧
      ∑ i ∈ Finset.range (k + steps), (-1 : ℝ) ^ i * omegaTermMag d i x ≤ ((r.2.2.2.1 : ℝ) - (r.2.2.2.2.1 : ℝ)) / (base : ℝ)
  | 0, k, _, _, _, _, _, _, _, _, _, hthi, hlo, hhi => by
      simpa [omegaLoopFast] using ⟨hthi, hlo, hhi⟩
  | steps + 1, k, neg, tlo, thi, plo, phi, nlo, nhi, hneg, htlo, hthi, hlo, hhi => by
      have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
      have hdk : 0 < (k + 1) * (d + 2 * k) := Nat.mul_pos (by omega) (by omega)
      have hdenN : 0 < base * ((k + 1) * (d + 2 * k)) := Nat.mul_pos hb hdk
      have hdenR : (0 : ℝ) < ((base * ((k + 1) * (d + 2 * k)) : Nat) : ℝ) := Nat.cast_pos.mpr hdenN
      have hsign : (if neg then -omegaTermMag d k x else omegaTermMag d k x) =
          (-1 : ℝ) ^ k * omegaTermMag d k x := by
        subst hneg
        by_cases hodd : k % 2 = 1
        · simp [hodd, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
        · have hev : k % 2 = 0 := by omega
          simp [hodd, Even.neg_one_pow (Nat.even_iff.mpr hev)]
      have hsum_succ : ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * omegaTermMag d i x =
          (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * omegaTermMag d i x) +
          (if neg then -omegaTermMag d k x else omegaTermMag d k x) := by
        rw [Finset.sum_range_succ, hsign]
      have hlo' : (((if neg then plo else plo + tlo : Nat) : ℝ) - ((if neg then nhi + thi else nhi : Nat) : ℝ)) / (base : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * omegaTermMag d i x := by
        rw [hsum_succ]; cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
        · have heq : ((plo : ℝ) + (tlo : ℝ) - (nhi : ℝ)) / (base : ℝ) = ((plo : ℝ) - (nhi : ℝ)) / (base : ℝ) + (tlo : ℝ) / (base : ℝ) := by ring
          linarith
        · have heq : ((plo : ℝ) - ((nhi : ℝ) + (thi : ℝ))) / (base : ℝ) = ((plo : ℝ) - (nhi : ℝ)) / (base : ℝ) - (thi : ℝ) / (base : ℝ) := by ring
          linarith
      have hhi' : ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * omegaTermMag d i x ≤
          (((if neg then phi else phi + thi : Nat) : ℝ) - ((if neg then nlo + tlo else nlo : Nat) : ℝ)) / (base : ℝ) := by
        rw [hsum_succ]; cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
        · have heq : ((phi : ℝ) + (thi : ℝ) - (nlo : ℝ)) / (base : ℝ) = ((phi : ℝ) - (nlo : ℝ)) / (base : ℝ) + (thi : ℝ) / (base : ℝ) := by ring
          linarith
        · have heq : ((phi : ℝ) - ((nlo : ℝ) + (tlo : ℝ))) / (base : ℝ) = ((phi : ℝ) - (nlo : ℝ)) / (base : ℝ) - (tlo : ℝ) / (base : ℝ) := by ring
          linarith
      have hterm_eq : omegaTermMag d (k + 1) x =
          omegaTermMag d k x * (x ^ 2 / 2) / (((k + 1) * (d + 2 * k) : Nat) : ℝ) := omegaTermMag_succ hd k x
      have htlo' : (((tlo * ulo) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) / (base : ℝ) ≤
          omegaTermMag d (k + 1) x := by
        rw [hterm_eq]
        have h1 : (((tlo * ulo) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) *
            ((base * ((k + 1) * (d + 2 * k)) : Nat) : ℝ) ≤ ((tlo * ulo : Nat) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (tlo * ulo) (base * ((k + 1) * (d + 2 * k)))
        have h2 : ((tlo : ℝ) / (base : ℝ)) * ((ulo : ℝ) / (base : ℝ)) ≤
            omegaTermMag d k x * (x ^ 2 / 2) :=
          mul_le_mul htlo hulo (by positivity) (omegaTermMag_nonneg hd k x)
        have h3 : (((tlo * ulo) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) / (base : ℝ) ≤
            ((tlo : ℝ) / (base : ℝ)) * ((ulo : ℝ) / (base : ℝ)) / (((k + 1) * (d + 2 * k) : Nat) : ℝ) := by
          have hdkR : (0 : ℝ) < (((k + 1) * (d + 2 * k) : Nat) : ℝ) := Nat.cast_pos.mpr hdk
          rw [div_le_div_iff₀ hbr hdkR]
          have h1' : (((tlo * ulo) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) *
              ((base : ℝ) * (((k + 1) * (d + 2 * k) : Nat) : ℝ)) ≤ (tlo : ℝ) * (ulo : ℝ) := by
            simpa [Nat.cast_mul] using h1
          have h4 : (((tlo * ulo) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) *
              (((k + 1) * (d + 2 * k) : Nat) : ℝ) ≤ (tlo : ℝ) * (ulo : ℝ) / (base : ℝ) := by
            rw [le_div_iff₀ hbr]; linarith
          calc (((tlo * ulo) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) *
                (((k + 1) * (d + 2 * k) : Nat) : ℝ)
              ≤ (tlo : ℝ) * (ulo : ℝ) / (base : ℝ) := h4
            _ = (tlo : ℝ) / (base : ℝ) * ((ulo : ℝ) / (base : ℝ)) * (base : ℝ) := by
                field_simp [hbr.ne']
        exact le_trans h3 (div_le_div_of_nonneg_right h2 (by positivity))
      have hthi' : omegaTermMag d (k + 1) x ≤
          (((thi * uhi + base * ((k + 1) * (d + 2 * k)) - 1) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) / (base : ℝ) := by
        rw [hterm_eq]
        have h1 : ((thi * uhi : Nat) : ℝ) ≤
            (((thi * uhi + base * ((k + 1) * (d + 2 * k)) - 1) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) *
            ((base * ((k + 1) * (d + 2 * k)) : Nat) : ℝ) := by
          exact_mod_cast nat_div_ceil_mul hdenN
        have h2 : omegaTermMag d k x * (x ^ 2 / 2) ≤ ((thi : ℝ) / (base : ℝ)) * ((uhi : ℝ) / (base : ℝ)) :=
          mul_le_mul hthi huhi (by positivity) (by positivity)
        have hdkR : (0 : ℝ) < (((k + 1) * (d + 2 * k) : Nat) : ℝ) := Nat.cast_pos.mpr hdk
        have h3 : ((thi : ℝ) / (base : ℝ)) * ((uhi : ℝ) / (base : ℝ)) / (((k + 1) * (d + 2 * k) : Nat) : ℝ) ≤
            (((thi * uhi + base * ((k + 1) * (d + 2 * k)) - 1) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) / (base : ℝ) := by
          rw [div_le_div_iff₀ hdkR hbr]
          have h1' : (thi : ℝ) * (uhi : ℝ) ≤
              (((thi * uhi + base * ((k + 1) * (d + 2 * k)) - 1) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) *
              ((base : ℝ) * (((k + 1) * (d + 2 * k) : Nat) : ℝ)) := by
            simpa [Nat.cast_mul] using h1
          have h4 : (thi : ℝ) * (uhi : ℝ) / (base : ℝ) ≤
              (((thi * uhi + base * ((k + 1) * (d + 2 * k)) - 1) / (base * ((k + 1) * (d + 2 * k))) : Nat) : ℝ) *
              (((k + 1) * (d + 2 * k) : Nat) : ℝ) := by
            rw [div_le_iff₀ hbr]; linarith
          calc (thi : ℝ) / (base : ℝ) * ((uhi : ℝ) / (base : ℝ)) * (base : ℝ)
              = (thi : ℝ) * (uhi : ℝ) / (base : ℝ) := by field_simp [hbr.ne']
            _ ≤ _ := h4
        exact le_trans (div_le_div_of_nonneg_right h2 hdkR.le) h3
      have hneg' : (!neg) = decide ((k + 1) % 2 = 1) := by
        subst hneg
        by_cases hodd : k % 2 = 1
        · have hne : (k + 1) % 2 ≠ 1 := by omega
          simp [hodd, hne]
        · have h1 : (k + 1) % 2 = 1 := by omega
          simp [hodd, h1]
      have hrec := omegaLoopFast_sound hb hd hulo huhi steps (k + 1) (!neg)
        ((tlo * ulo) / (base * ((k + 1) * (d + 2 * k))))
        ((thi * uhi + base * ((k + 1) * (d + 2 * k)) - 1) / (base * ((k + 1) * (d + 2 * k))))
        (if neg then plo else plo + tlo) (if neg then phi else phi + thi)
        (if neg then nlo + tlo else nlo) (if neg then nhi + thi else nhi)
        hneg' htlo' hthi' hlo' hhi'
      have hk : k + 1 + steps = k + (steps + 1) := by omega
      simpa [omegaLoopFast, hk] using hrec

theorem sphericalBesselIvFast_sound {base d N : Nat} {xIv : FixedIv} {x : ℝ}
    (hok : sphericalBesselTailOk base d N xIv = true)
    (hx : xIv.contains base x) :
    (sphericalBesselIvFast base d N xIv).contains base (sphericalBessel d x) := by
  unfold sphericalBesselTailOk at hok
  simp only [decide_eq_true_eq] at hok
  rcases hok with ⟨hb, hd, htail_int⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hu : ((xIv.sqr base).divNat 2).contains base (x ^ 2 / 2) := by
    have hsq := FixedIv.sqr_sound hb hx
    simpa [sq] using FixedIv.divNat_sound hb (by omega : 0 < 2) hsq
  set uIv := (xIv.sqr base).divNat 2
  have hulo : (uIv.lo.toNat : ℝ) / (base : ℝ) ≤ x ^ 2 / 2 := by
    by_cases hnn : 0 ≤ uIv.lo
    · have h1 : (uIv.lo.toNat : ℝ) = (uIv.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
      rw [h1]; exact hu.1
    · have h0 : uIv.lo.toNat = 0 := Int.toNat_of_nonpos (by omega)
      rw [h0]; simp; positivity
  have huhi : x ^ 2 / 2 ≤ (uIv.hi.toNat : ℝ) / (base : ℝ) := by
    have hnn : 0 ≤ uIv.hi := by
      have h1 : (0 : ℝ) ≤ fixedVal base uIv.hi := le_trans (by positivity) hu.2
      unfold fixedVal at h1
      exact_mod_cast (div_nonneg_iff.mp h1).resolve_right (fun hc => by linarith) |>.1
    have h1 : (uIv.hi.toNat : ℝ) = (uIv.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [h1]; exact hu.2
  have ht0 : omegaTermMag d 0 x = 1 := by simp [omegaTermMag, risingEven]
  have hloop := omegaLoopFast_sound hb hd hulo huhi N 0 false base base 0 0 0 0 (by decide)
    (by rw [ht0, div_self hbr.ne']) (by rw [ht0, div_self hbr.ne']) (by simp) (by simp)
  simp only [Nat.zero_add] at hloop
  have hstep : x ^ 2 / 2 ≤ (((N + 1) * (d + 2 * N) : Nat) : ℝ) / 2 := by
    have h1 : x ^ 2 / 2 ≤ fixedVal base uIv.hi := hu.2
    have h2 : fixedVal base uIv.hi ≤ (((N + 1) * (d + 2 * N) : Nat) : ℝ) / 2 := by
      unfold fixedVal; rw [div_le_div_iff₀ hbr (by norm_num)]
      have hc : ((2 * uIv.hi : Int) : ℝ) ≤ ((((N + 1) * (d + 2 * N) : Nat) : Int) * (base : Int) : ℝ) := by
        exact_mod_cast htail_int
      push_cast at hc ⊢; linarith
    exact le_trans h1 h2
  set r := omegaLoopFast base d uIv.lo.toNat uIv.hi.toNat N 0 false base base 0 0 0 0
  have htb := sphericalBessel_tail_bound hd hstep
  have hbd : -(2 * ((r.2.1 : ℝ) / (base : ℝ))) ≤ sphericalBessel d x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * omegaTermMag d k x ∧
      sphericalBessel d x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * omegaTermMag d k x ≤ 2 * ((r.2.1 : ℝ) / (base : ℝ)) :=
    abs_le.mp (le_trans htb (by linarith [hloop.1]))
  unfold FixedIv.contains sphericalBesselIvFast fixedVal
  dsimp only []
  have h1 : (((Int.ofNat r.2.2.1 - Int.ofNat r.2.2.2.2.2 - 2 * Int.ofNat r.2.1 : Int) : ℝ) / (base : ℝ)) =
      ((r.2.2.1 : ℝ) - (r.2.2.2.2.2 : ℝ)) / (base : ℝ) - 2 * ((r.2.1 : ℝ) / (base : ℝ)) := by
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have h2 : (((Int.ofNat r.2.2.2.1 - Int.ofNat r.2.2.2.2.1 + 2 * Int.ofNat r.2.1 : Int) : ℝ) / (base : ℝ)) =
      ((r.2.2.2.1 : ℝ) - (r.2.2.2.2.1 : ℝ)) / (base : ℝ) + 2 * ((r.2.1 : ℝ) / (base : ℝ)) := by
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  change (((Int.ofNat r.2.2.1 - Int.ofNat r.2.2.2.2.2 - 2 * Int.ofNat r.2.1 : Int) : ℝ) / (base : ℝ)) ≤ _ ∧
    _ ≤ (((Int.ofNat r.2.2.2.1 - Int.ofNat r.2.2.2.2.1 + 2 * Int.ofNat r.2.1 : Int) : ℝ) / (base : ℝ))
  rw [h1, h2]
  exact ⟨by linarith [hbd.1, hloop.2.1], by linarith [hbd.2, hloop.2.2]⟩

theorem bochBase_pos : 0 < bochBase := by decide

theorem piIvLit_sound : piIvLit.contains bochBase Real.pi := by
  have hchk : checkPiHalfIv bochBase 12 aPiLit bPiLit = true := by rfl
  exact checkPiHalfIv_sound bochBase_pos hchk

theorem twoPiIvLit_sound : twoPiIvLit.contains bochBase (2 * Real.pi) := by
  have h1 := FixedIv.add_sound piIvLit_sound piIvLit_sound
  have h2 : twoPiIvLit = piIvLit.add piIvLit := by decide
  rw [h2]; simpa [two_mul] using h1

def cosSinAnyIv (zIv : FixedIv) : FixedIv × FixedIv :=
  let q : Nat := zIv.lo.toNat / twoPiIvLit.hi.toNat
  let r : FixedIv := ⟨zIv.lo - (q : Int) * twoPiIvLit.hi, zIv.hi - (q : Int) * twoPiIvLit.lo⟩
  if piIvLit.hi ≤ r.lo then
    let r2 : FixedIv := ⟨r.lo - piIvLit.hi, r.hi - piIvLit.lo⟩
    ((cosNonnegIv bochBase 10 r2).neg, (sinNonnegIv bochBase 10 r2).neg)
  else
    (cosNonnegIv bochBase 10 r, sinNonnegIv bochBase 10 r)

theorem cosSinAnyIv_sound {zIv : FixedIv} {z : ℝ}
    (hnn : 0 ≤ zIv.lo) (hz : zIv.contains bochBase z) :
    (cosSinAnyIv zIv).1.contains bochBase (Real.cos z) ∧
    (cosSinAnyIv zIv).2.contains bochBase (Real.sin z) := by
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have h2pi := twoPiIvLit_sound
  have h2pi_hi_pos : 0 < twoPiIvLit.hi := by decide
  have h2pi_hi_toNat : (twoPiIvLit.hi.toNat : Int) = twoPiIvLit.hi := Int.toNat_of_nonneg h2pi_hi_pos.le
  have hzlo_toNat : (zIv.lo.toNat : Int) = zIv.lo := Int.toNat_of_nonneg hnn
  set q : Nat := zIv.lo.toNat / twoPiIvLit.hi.toNat
  set r : FixedIv := ⟨zIv.lo - (q : Int) * twoPiIvLit.hi, zIv.hi - (q : Int) * twoPiIvLit.lo⟩
  have hr_lo_nn : 0 ≤ r.lo := by
    have hmul : q * twoPiIvLit.hi.toNat ≤ zIv.lo.toNat := Nat.div_mul_le_self _ _
    have hmulZ : (q : Int) * (twoPiIvLit.hi.toNat : Int) ≤ (zIv.lo.toNat : Int) := by exact_mod_cast hmul
    rw [h2pi_hi_toNat, hzlo_toNat] at hmulZ
    dsimp only [r]; linarith
  have hr_cont : r.contains bochBase (z - (q : ℝ) * (2 * Real.pi)) := by
    unfold FixedIv.contains fixedVal at hz h2pi ⊢
    dsimp only [r]
    have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    constructor
    · push_cast; rw [sub_div, mul_div_assoc]; nlinarith [hz.1, h2pi.2]
    · push_cast; rw [sub_div, mul_div_assoc]; nlinarith [hz.2, h2pi.1]
  have hrv_nn : 0 ≤ z - (q : ℝ) * (2 * Real.pi) :=
    le_trans (div_nonneg (by exact_mod_cast hr_lo_nn) hbr.le) hr_cont.1
  have hcos_per : Real.cos z = Real.cos (z - (q : ℝ) * (2 * Real.pi)) := by
    have h := Real.cos_sub_nat_mul_two_pi z q
    simpa [mul_comm] using h.symm
  have hsin_per : Real.sin z = Real.sin (z - (q : ℝ) * (2 * Real.pi)) := by
    have h := Real.sin_sub_nat_mul_two_pi z q
    simpa [mul_comm] using h.symm
  unfold cosSinAnyIv
  dsimp only []
  split_ifs with hge
  · set r2 : FixedIv := ⟨r.lo - piIvLit.hi, r.hi - piIvLit.lo⟩
    have hr2_cont : r2.contains bochBase (z - (q : ℝ) * (2 * Real.pi) - Real.pi) := by
      have hpi := piIvLit_sound
      exact FixedIv.sub_sound hr_cont hpi
    have hr2_nn : 0 ≤ z - (q : ℝ) * (2 * Real.pi) - Real.pi := by
      have h1 : 0 ≤ r2.lo := by dsimp only [r2]; linarith
      exact le_trans (div_nonneg (by exact_mod_cast h1) hbr.le) hr2_cont.1
    have hc := FixedIv.neg_sound (cosNonnegIv_sound (k := 10) bochBase_pos hr2_nn hr2_cont)
    have hs := FixedIv.neg_sound (sinNonnegIv_sound (k := 10) bochBase_pos hr2_nn hr2_cont)
    rw [hcos_per, hsin_per]
    have hcp : -Real.cos (z - (q : ℝ) * (2 * Real.pi) - Real.pi) = Real.cos (z - (q : ℝ) * (2 * Real.pi)) := by
      rw [Real.cos_sub_pi]; ring
    have hsp : -Real.sin (z - (q : ℝ) * (2 * Real.pi) - Real.pi) = Real.sin (z - (q : ℝ) * (2 * Real.pi)) := by
      rw [Real.sin_sub_pi]; ring
    rw [hcp] at hc; rw [hsp] at hs
    exact ⟨hc, hs⟩
  · rw [hcos_per, hsin_per]
    exact ⟨cosNonnegIv_sound (k := 10) bochBase_pos hrv_nn hr_cont,
           sinNonnegIv_sound (k := 10) bochBase_pos hrv_nn hr_cont⟩

def anchorJ0_30 : FixedIv := sphericalBesselIvFast bochBase 2 66 (FixedIv.ofInt bochBase 30)
def anchorJ0p_30 : FixedIv := (FixedIv.ofInt bochBase (-15)).mul bochBase (sphericalBesselIvFast bochBase 4 66 (FixedIv.ofInt bochBase 30))

def anchorU30 : FixedIv :=
  let z0 := FixedIv.ofInt bochBase 30
  let c1 := z0.add (FixedIv.ofRat bochBase 1 60)
  ((c1.mul bochBase (anchorJ0_30.sqr bochBase)).add (anchorJ0_30.mul bochBase anchorJ0p_30)).add
    (z0.mul bochBase (anchorJ0p_30.sqr bochBase))

def anchorAB1_30 : FixedIv × FixedIv :=
  let z0 := FixedIv.ofInt bochBase 30
  let sq := z0.sqrtNonneg bochBase
  let au := sq.mul bochBase anchorJ0_30
  let av := (anchorJ0_30.mul bochBase ((sq.add sq).invPos bochBase)).add (sq.mul bochBase anchorJ0p_30)
  let cs30 := cosSinAnyIv z0
  let cs60 := cosSinAnyIv (FixedIv.ofInt bochBase 60)
  let a := (au.mul bochBase cs30.1).sub (av.mul bochBase cs30.2)
  let b := (au.mul bochBase cs30.2).add (av.mul bochBase cs30.1)
  let a1 := (a.add (b.divNat 240)).add (((a.mul bochBase cs60.1).add (b.mul bochBase cs60.2)).divNat 14400)
  let b1 := (b.sub (a.divNat 240)).add (((a.mul bochBase cs60.2).sub (b.mul bochBase cs60.1)).divNat 14400)
  (a1, b1)

theorem anchorJ0_30_sound : anchorJ0_30.contains bochBase (besselJ0 30) := by
  have hok : sphericalBesselTailOk bochBase 2 66 (FixedIv.ofInt bochBase 30) = true := by rfl
  have h30 : (FixedIv.ofInt bochBase 30).contains bochBase (30 : ℝ) := by
    simpa using FixedIv.ofInt_sound bochBase_pos 30
  rw [besselJ0_eq_sphericalBessel_two]
  exact sphericalBesselIvFast_sound hok h30

theorem anchorJ0p_30_sound : anchorJ0p_30.contains bochBase (besselJ0Deriv 30) := by
  rw [besselJ0Deriv_eq_sphericalBessel_four]
  have hok : sphericalBesselTailOk bochBase 4 66 (FixedIv.ofInt bochBase 30) = true := by rfl
  have h30 : (FixedIv.ofInt bochBase 30).contains bochBase (30 : ℝ) := by
    simpa using FixedIv.ofInt_sound bochBase_pos 30
  have h15 : (FixedIv.ofInt bochBase (-15)).contains bochBase (-(30 / 2 : ℝ)) := by
    have := FixedIv.ofInt_sound bochBase_pos (-15)
    convert this using 1; norm_num
  exact FixedIv.mul_sound bochBase_pos h15 (sphericalBesselIvFast_sound hok h30)

theorem lyapunovU_30_le : lyapunovU 30 ≤ ((7980 : ℝ) / 10000) ^ 2 := by
  have h30 : (FixedIv.ofInt bochBase 30).contains bochBase (30 : ℝ) := by
    simpa using FixedIv.ofInt_sound bochBase_pos 30
  have h60 : (FixedIv.ofRat bochBase 1 60).contains bochBase (1 / (2 * (30 : ℝ))) := by
    have := FixedIv.ofRat_sound bochBase_pos 1 (q := 60) (by decide)
    convert this using 1; norm_num
  have hu : anchorU30.contains bochBase (lyapunovU 30) := by
    unfold anchorU30 lyapunovU
    refine FixedIv.add_sound (FixedIv.add_sound
      (FixedIv.mul_sound bochBase_pos (FixedIv.add_sound h30 h60) (by simpa [sq] using FixedIv.sqr_sound bochBase_pos anchorJ0_30_sound))
      (FixedIv.mul_sound bochBase_pos anchorJ0_30_sound anchorJ0p_30_sound))
      (FixedIv.mul_sound bochBase_pos h30 (by simpa [sq] using FixedIv.sqr_sound bochBase_pos anchorJ0p_30_sound))
  have hchk : anchorU30.hi * 100000000 ≤ 7980 * 7980 * (bochBase : Int) := of_decide_eq_true (rfl : decide _ = true)
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have hle : fixedVal bochBase anchorU30.hi ≤ ((7980 : ℝ) / 10000) ^ 2 := by
    unfold fixedVal
    have hq : ((7980 : ℝ) / 10000) ^ 2 = ((7980 * 7980 : Int) : ℝ) / (100000000 : ℝ) := by norm_num
    rw [hq, div_le_div_iff₀ hbr (by norm_num)]
    exact_mod_cast hchk
  exact le_trans hu.2 hle

theorem anchorAB1_30_sub :
    decide (a1_30Lit.lo ≤ anchorAB1_30.1.lo ∧ anchorAB1_30.1.hi ≤ a1_30Lit.hi ∧
            b1_30Lit.lo ≤ anchorAB1_30.2.lo ∧ anchorAB1_30.2.hi ≤ b1_30Lit.hi) = true := by rfl

private lemma contains_of_sub {a b : FixedIv} {x : ℝ}
    (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) (ha : a.contains bochBase x) :
    b.contains bochBase x := by
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  unfold FixedIv.contains fixedVal at ha ⊢
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hbr.le) ha.1
  · exact le_trans ha.2 (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hbr.le)

theorem a1_b1_30Lit_sound :
    a1_30Lit.contains bochBase (asympA1 30) ∧ b1_30Lit.contains bochBase (asympB1 30) := by
  have hsub := of_decide_eq_true anchorAB1_30_sub
  have h30 : (FixedIv.ofInt bochBase 30).contains bochBase (30 : ℝ) := by
    simpa using FixedIv.ofInt_sound bochBase_pos 30
  have h60 : (FixedIv.ofInt bochBase 60).contains bochBase (2 * (30 : ℝ)) := by
    have := FixedIv.ofInt_sound bochBase_pos 60; convert this using 1; norm_num
  have hsq := FixedIv.sqrtNonneg_sound bochBase_pos (by decide) h30
  have hau := FixedIv.mul_sound bochBase_pos hsq anchorJ0_30_sound
  have h2sq : (((FixedIv.ofInt bochBase 30).sqrtNonneg bochBase).add ((FixedIv.ofInt bochBase 30).sqrtNonneg bochBase)).contains
      bochBase (2 * Real.sqrt 30) := by simpa [two_mul] using FixedIv.add_sound hsq hsq
  have h2sq_pos : 0 < (((FixedIv.ofInt bochBase 30).sqrtNonneg bochBase).add ((FixedIv.ofInt bochBase 30).sqrtNonneg bochBase)).lo :=
    of_decide_eq_true (rfl : decide _ = true)
  have hinv2sq := FixedIv.invPos_sound bochBase_pos h2sq_pos h2sq
  have hav : (((anchorJ0_30.mul bochBase (((FixedIv.ofInt bochBase 30).sqrtNonneg bochBase).add
      ((FixedIv.ofInt bochBase 30).sqrtNonneg bochBase) |>.invPos bochBase)).add
      (((FixedIv.ofInt bochBase 30).sqrtNonneg bochBase).mul bochBase anchorJ0p_30))).contains bochBase (asympV 30) := by
    unfold asympV; rw [div_eq_mul_inv]
    exact FixedIv.add_sound (FixedIv.mul_sound bochBase_pos anchorJ0_30_sound hinv2sq)
      (FixedIv.mul_sound bochBase_pos hsq anchorJ0p_30_sound)
  have hcs30 := cosSinAnyIv_sound (by decide) h30
  have hcs60 := cosSinAnyIv_sound (by decide) h60
  have hA := FixedIv.sub_sound (FixedIv.mul_sound bochBase_pos hau hcs30.1) (FixedIv.mul_sound bochBase_pos hav hcs30.2)
  have hB := FixedIv.add_sound (FixedIv.mul_sound bochBase_pos hau hcs30.2) (FixedIv.mul_sound bochBase_pos hav hcs30.1)
  have h240 : (8 * (30 : ℝ)) = ((240 : Nat) : ℝ) := by norm_num
  have h14400 : (16 * (30 : ℝ) ^ 2) = ((14400 : Nat) : ℝ) := by norm_num
  refine ⟨contains_of_sub hsub.1 hsub.2.1 ?_, contains_of_sub hsub.2.2.1 hsub.2.2.2 ?_⟩
  · unfold anchorAB1_30 asympA1; rw [h240, h14400]
    exact FixedIv.add_sound (FixedIv.add_sound hA (FixedIv.divNat_sound bochBase_pos (by decide) hB))
      (FixedIv.divNat_sound bochBase_pos (by decide)
        (FixedIv.add_sound (FixedIv.mul_sound bochBase_pos hA hcs60.1) (FixedIv.mul_sound bochBase_pos hB hcs60.2)))
  · unfold anchorAB1_30 asympB1; rw [h240, h14400]
    exact FixedIv.add_sound (FixedIv.sub_sound hB (FixedIv.divNat_sound bochBase_pos (by decide) hA))
      (FixedIv.divNat_sound bochBase_pos (by decide)
        (FixedIv.sub_sound (FixedIv.mul_sound bochBase_pos hA hcs60.2) (FixedIv.mul_sound bochBase_pos hB hcs60.1)))


end C100a
