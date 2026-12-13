module

public import C100a.CombCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open Finset

private lemma sub_mul_div_mod {m q d : Nat} (hd : 0 < d) (h : q * d ≤ m) :
    (m - q * d) / d = m / d - q ∧ (m - q * d) % d = m % d := by
  have h1 := Nat.div_add_mod m d
  have h2 := Nat.div_add_mod (m - q * d) d
  have hr1 := Nat.mod_lt m hd
  have hr2 := Nat.mod_lt (m - q * d) hd
  have hq : q ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr h
  have hmul : d * (m / d - q) + m % d = m - q * d := by
    have : d * (m / d - q) + q * d = d * (m / d) := by
      rw [Nat.mul_comm q d, ← Nat.mul_add, Nat.sub_add_cancel hq]
    omega
  have heq : d * ((m - q * d) / d) + (m - q * d) % d = d * (m / d - q) + m % d := by omega
  have hdiv : (m - q * d) / d = m / d - q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : d * ((m - q * d) / d + 1) ≤ d * (m / d - q) := Nat.mul_le_mul_left d hlt
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · have : d * (m / d - q + 1) ≤ d * ((m - q * d) / d) := Nat.mul_le_mul_left d hgt
      rw [Nat.mul_add, Nat.mul_one] at this; omega
  exact ⟨hdiv, by rw [hdiv] at heq; omega⟩

theorem isSubmask_add (a b : Nat) :
    ∀ m t : Nat, m < 2 ^ (a + b) → t < 2 ^ (a + b) →
      isSubmask (a + b) m t =
        (isSubmask a (m / 2 ^ b) (t / 2 ^ b) && isSubmask b (m % 2 ^ b) (t % 2 ^ b)) := by
  induction a with
  | zero =>
      intro m t hm ht
      simp only [Nat.zero_add, isSubmask, Bool.true_and] at hm ht ⊢
      rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt ht]
  | succ a ih =>
      intro m t hm ht
      have hpow : a + 1 + b = (a + b) + 1 := by omega
      rw [hpow] at hm ht ⊢
      have hsplit : 2 ^ (a + b) = 2 ^ a * 2 ^ b := Nat.pow_add 2 a b
      have hbp : 0 < 2 ^ b := Nat.pow_pos (by omega)
      have hdiv_lt : m < 2 ^ (a + b) ↔ m / 2 ^ b < 2 ^ a := by
        rw [Nat.div_lt_iff_lt_mul hbp, ← hsplit]
      have htdiv_lt : t < 2 ^ (a + b) ↔ t / 2 ^ b < 2 ^ a := by
        rw [Nat.div_lt_iff_lt_mul hbp, ← hsplit]
      conv_lhs => unfold isSubmask
      conv_rhs => arg 1; unfold isSubmask
      dsimp only []
      by_cases hlt : m < 2 ^ (a + b)
      · have hlt' : m / 2 ^ b < 2 ^ a := hdiv_lt.mp hlt
        simp only [hlt, hlt', ↓reduceIte]
        by_cases htlt : t < 2 ^ (a + b)
        · have htlt' : t / 2 ^ b < 2 ^ a := htdiv_lt.mp htlt
          simp only [htlt, htlt', decide_true, Bool.true_and]
          exact ih m t hlt htlt
        · have htlt' : ¬ (t / 2 ^ b < 2 ^ a) := fun hc => htlt (htdiv_lt.mpr hc)
          simp [htlt, htlt']
      · have hlt' : ¬ (m / 2 ^ b < 2 ^ a) := fun hc => hlt (hdiv_lt.mpr hc)
        simp only [hlt, hlt', ↓reduceIte]
        have hm_sub : m - 2 ^ (a + b) < 2 ^ (a + b) := by
          have : 2 ^ (a + b + 1) = 2 ^ (a + b) + 2 ^ (a + b) := by simp only [Nat.pow_succ]; omega
          omega
        have hm_dm := sub_mul_div_mod hbp (by rw [← hsplit]; omega : 2 ^ a * 2 ^ b ≤ m)
        rw [← hsplit] at hm_dm
        by_cases htlt : t < 2 ^ (a + b)
        · have htlt' : t / 2 ^ b < 2 ^ a := htdiv_lt.mp htlt
          simp only [htlt, htlt', ↓reduceIte]
          rw [ih (m - 2 ^ (a + b)) t hm_sub htlt, hm_dm.1, hm_dm.2]
        · have htlt' : ¬ (t / 2 ^ b < 2 ^ a) := fun hc => htlt (htdiv_lt.mpr hc)
          simp only [htlt, htlt', ↓reduceIte]
          have ht_sub : t - 2 ^ (a + b) < 2 ^ (a + b) := by
            have : 2 ^ (a + b + 1) = 2 ^ (a + b) + 2 ^ (a + b) := by simp only [Nat.pow_succ]; omega
            omega
          have ht_dm := sub_mul_div_mod hbp (by rw [← hsplit]; omega : 2 ^ a * 2 ^ b ≤ t)
          rw [← hsplit] at ht_dm
          rw [ih (m - 2 ^ (a + b)) (t - 2 ^ (a + b)) hm_sub ht_sub, hm_dm.1, hm_dm.2, ht_dm.1, ht_dm.2]

theorem hyperGet_hyperReplicate {α : Type} (v : α) :
    ∀ (k m : Nat), hyperGet k (hyperReplicate v k) m = v
  | 0, _ => rfl
  | k + 1, m => by
      unfold hyperReplicate hyperGet
      split_ifs <;> exact hyperGet_hyperReplicate v k _

private lemma pow2Fast_eq : ∀ k : Nat, pow2Fast k = 2 ^ k
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | _ + 12 => rfl

theorem hyperGet_hyperAddAt :
    ∀ (k idx : Nat) (w : Int) (h : Hyper k Int) (m : Nat),
      idx < 2 ^ k → m < 2 ^ k →
      hyperGet k (hyperAddAt k idx w h) m = hyperGet k h m + if m = idx then w else 0
  | 0, idx, w, h, m, hi, hm => by
      have h1 : idx = 0 := by omega
      have h2 : m = 0 := by omega
      subst h1; subst h2; rfl
  | k + 1, idx, w, (l, r), m, hi, hm => by
      unfold hyperAddAt
      dsimp only []
      rw [pow2Fast_eq]
      by_cases hidx : idx < 2 ^ k <;> by_cases hmlt : m < 2 ^ k
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        exact hyperGet_hyperAddAt k idx w l m hidx hmlt
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        have hne : m ≠ idx := by omega
        simp [hne]
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        have hne : m ≠ idx := by omega
        simp [hne]
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        have hi' : idx - 2 ^ k < 2 ^ k := by simp only [Nat.pow_succ] at hi; omega
        have hm' : m - 2 ^ k < 2 ^ k := by simp only [Nat.pow_succ] at hm; omega
        rw [hyperGet_hyperAddAt k (idx - 2 ^ k) w r (m - 2 ^ k) hi' hm']
        have hiff : m - 2 ^ k = idx - 2 ^ k ↔ m = idx := by omega
        simp [hiff]

theorem hyperGet_hyperOrAt :
    ∀ (k idx : Nat) (h : Hyper k Bool) (m : Nat),
      idx < 2 ^ k → m < 2 ^ k →
      hyperGet k (hyperOrAt k idx h) m = (decide (m = idx) || hyperGet k h m)
  | 0, idx, h, m, hi, hm => by
      have h1 : idx = 0 := by omega
      have h2 : m = 0 := by omega
      subst h1; subst h2; rfl
  | k + 1, idx, (l, r), m, hi, hm => by
      unfold hyperOrAt
      dsimp only []
      rw [pow2Fast_eq]
      by_cases hidx : idx < 2 ^ k <;> by_cases hmlt : m < 2 ^ k
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        exact hyperGet_hyperOrAt k idx l m hidx hmlt
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        have hne : m ≠ idx := by omega
        simp [hne]
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        have hne : m ≠ idx := by omega
        simp [hne]
      · simp only [hidx, hmlt, ↓reduceIte, hyperGet]
        have hi' : idx - 2 ^ k < 2 ^ k := by simp only [Nat.pow_succ] at hi; omega
        have hm' : m - 2 ^ k < 2 ^ k := by simp only [Nat.pow_succ] at hm; omega
        rw [hyperGet_hyperOrAt k (idx - 2 ^ k) r (m - 2 ^ k) hi' hm']
        have hiff : m - 2 ^ k = idx - 2 ^ k ↔ m = idx := by omega
        simp [hiff]

theorem hyperGet_hyperZip {α β γ : Type} (f : α → β → γ) :
    ∀ (k : Nat) (a : Hyper k α) (b : Hyper k β) (m : Nat),
      hyperGet k (hyperZip f k a b) m = f (hyperGet k a m) (hyperGet k b m)
  | 0, _, _, _ => rfl
  | k + 1, (l1, r1), (l2, r2), m => by
      unfold hyperZip hyperGet
      split_ifs <;> exact hyperGet_hyperZip f k _ _ _

theorem hyperAll_eq_true {α : Type} (p : α → Bool) :
    ∀ (k : Nat) (h : Hyper k α), hyperAll p k h = true → ∀ m < 2 ^ k, p (hyperGet k h m) = true
  | 0, _, hok, _, _ => hok
  | k + 1, (l, r), hok, m, hm => by
      unfold hyperAll at hok; simp only [Bool.and_eq_true] at hok
      unfold hyperGet; split_ifs with hlt
      · exact hyperAll_eq_true p k l hok.1 m hlt
      · exact hyperAll_eq_true p k r hok.2 (m - 2 ^ k) (by simp only [Nat.pow_succ] at hm; omega)

theorem hyperBeqInt_eq_true :
    ∀ (k : Nat) (a b : Hyper k Int), hyperBeqInt k a b = true →
      ∀ m < 2 ^ k, hyperGet k a m = hyperGet k b m
  | 0, a, b, hok, _, _ => by
      unfold hyperBeqInt at hok; exact of_decide_eq_true hok
  | k + 1, (l1, r1), (l2, r2), hok, m, hm => by
      unfold hyperBeqInt at hok; simp only [Bool.and_eq_true] at hok
      unfold hyperGet; split_ifs with hlt
      · exact hyperBeqInt_eq_true k l1 l2 hok.1 m hlt
      · exact hyperBeqInt_eq_true k r1 r2 hok.2 (m - 2 ^ k) (by simp only [Nat.pow_succ] at hm; omega)

theorem hyperGet_hyperSosInt :
    ∀ (k : Nat) (h : Hyper k Int) (m : Nat), m < 2 ^ k →
      hyperGet k (hyperSosInt k h) m =
        ∑ t ∈ Finset.range (2 ^ k), if isSubmask k m t then hyperGet k h t else 0
  | 0, h, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0
      simp [hyperSosInt, hyperGet, isSubmask]
  | k + 1, (l, r), m, hm => by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by simp only [Nat.pow_succ]; omega
      rw [hpow, Finset.sum_range_add]
      unfold hyperSosInt
      by_cases hlt : m < 2 ^ k
      · conv_lhs => unfold hyperGet
        simp only [hlt, ↓reduceIte]
        rw [hyperGet_hyperSosInt k l m hlt]
        have h1 : (∑ t ∈ Finset.range (2 ^ k), if isSubmask (k + 1) m t then hyperGet (k + 1) (l, r) t else 0) =
            ∑ t ∈ Finset.range (2 ^ k), if isSubmask k m t then hyperGet k l t else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have htlt : t < 2 ^ k := Finset.mem_range.mp ht
          simp [isSubmask, hyperGet, hlt, htlt]
        have h2 : (∑ t ∈ Finset.range (2 ^ k), if isSubmask (k + 1) m (2 ^ k + t) then hyperGet (k + 1) (l, r) (2 ^ k + t) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          have hnot : ¬ (2 ^ k + t < 2 ^ k) := by omega
          simp [isSubmask, hlt, hnot]
        rw [h1, h2, add_zero]
      · have hm' : m - 2 ^ k < 2 ^ k := by omega
        conv_lhs => unfold hyperGet
        simp only [hlt, ↓reduceIte]
        rw [hyperGet_hyperZip, hyperGet_hyperSosInt k l (m - 2 ^ k) hm', hyperGet_hyperSosInt k r (m - 2 ^ k) hm']
        have h1 : (∑ t ∈ Finset.range (2 ^ k), if isSubmask (k + 1) m t then hyperGet (k + 1) (l, r) t else 0) =
            ∑ t ∈ Finset.range (2 ^ k), if isSubmask k (m - 2 ^ k) t then hyperGet k l t else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have htlt : t < 2 ^ k := Finset.mem_range.mp ht
          simp [isSubmask, hyperGet, hlt, htlt]
        have h2 : (∑ t ∈ Finset.range (2 ^ k), if isSubmask (k + 1) m (2 ^ k + t) then hyperGet (k + 1) (l, r) (2 ^ k + t) else 0) =
            ∑ t ∈ Finset.range (2 ^ k), if isSubmask k (m - 2 ^ k) t then hyperGet k r t else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hnot : ¬ (2 ^ k + t < 2 ^ k) := by omega
          have hsub : 2 ^ k + t - 2 ^ k = t := by omega
          simp [isSubmask, hyperGet, hlt, hnot, hsub]
        rw [h1, h2]

theorem hyperGet_hyperSosOr_false :
    ∀ (k : Nat) (h : Hyper k Bool) (m : Nat), m < 2 ^ k →
      (∀ t < 2 ^ k, isSubmask k m t = true → hyperGet k h t = false) →
      hyperGet k (hyperSosOr k h) m = false
  | 0, h, m, hm, hall => by
      have hm0 : m = 0 := by omega
      subst hm0
      exact hall 0 (by decide) rfl
  | k + 1, (l, r), m, hm, hall => by
      unfold hyperSosOr
      by_cases hlt : m < 2 ^ k
      · unfold hyperGet; simp only [hlt, ↓reduceIte]
        refine hyperGet_hyperSosOr_false k l m hlt fun t ht hsub => ?_
        have hsub' : isSubmask (k + 1) m t = true := by simp [isSubmask, hlt, ht, hsub]
        have h1 := hall t (by simp only [Nat.pow_succ]; omega) hsub'
        simpa [hyperGet, ht] using h1
      · have hm' : m - 2 ^ k < 2 ^ k := by simp only [Nat.pow_succ] at hm; omega
        unfold hyperGet; simp only [hlt, ↓reduceIte]
        rw [hyperGet_hyperZip]
        have h1 : hyperGet k (hyperSosOr k l) (m - 2 ^ k) = false := by
          refine hyperGet_hyperSosOr_false k l (m - 2 ^ k) hm' fun t ht hsub => ?_
          have hsub' : isSubmask (k + 1) m t = true := by simp [isSubmask, hlt, ht, hsub]
          simpa [hyperGet, ht] using hall t (by simp only [Nat.pow_succ]; omega) hsub'
        have h2 : hyperGet k (hyperSosOr k r) (m - 2 ^ k) = false := by
          refine hyperGet_hyperSosOr_false k r (m - 2 ^ k) hm' fun t ht hsub => ?_
          have hnot : ¬ (2 ^ k + t < 2 ^ k) := by omega
          have hadd : 2 ^ k + t - 2 ^ k = t := by omega
          have hsub' : isSubmask (k + 1) m (2 ^ k + t) = true := by simp [isSubmask, hlt, hnot, hadd, hsub]
          simpa [hyperGet, hnot, hadd] using hall (2 ^ k + t) (by simp only [Nat.pow_succ]; omega) hsub'
        simp [h1, h2]

def optHyperGet (k : Nat) (o : Option (Hyper k Int)) (m : Nat) : Int :=
  match o with | none => 0 | some h => hyperGet k h m

private lemma optHyperGet_add (k : Nat) (a b : Option (Hyper k Int)) (m : Nat) :
    optHyperGet k (addOptHyper k a b) m = optHyperGet k a m + optHyperGet k b m := by
  cases a <;> cases b <;> simp [addOptHyper, optHyperGet, hyperGet_hyperZip]

private lemma sumOptPairPass_sum (k : Nat) (m : Nat) :
    ∀ xs : List (Option (Hyper k Int)),
      ((sumOptPairPass k xs).map (optHyperGet k · m)).sum = (xs.map (optHyperGet k · m)).sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [sumOptPairPass, List.map_cons, List.sum_cons, optHyperGet_add, sumOptPairPass_sum k m rest]
      omega

private lemma sumOptPairPass_len (k : Nat) :
    ∀ xs : List (Option (Hyper k Int)), 2 * (sumOptPairPass k xs).length ≤ xs.length + 1
  | [] => by simp [sumOptPairPass]
  | [_] => by simp [sumOptPairPass]
  | _ :: _ :: rest => by
      have ih := sumOptPairPass_len k rest
      simp only [sumOptPairPass, List.length_cons] at ih ⊢; omega

private lemma optHyperGet_sumOptTreeAux (k : Nat) (m : Nat) :
    ∀ (fuel : Nat) (xs : List (Option (Hyper k Int))), xs.length ≤ 2 ^ fuel →
      optHyperGet k (sumOptTreeAux k fuel xs) m = (xs.map (optHyperGet k · m)).sum
  | 0, [], _ => rfl
  | 0, [x], _ => by simp [sumOptTreeAux]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | fuel + 1, [], _ => rfl
  | fuel + 1, [x], _ => by simp [sumOptTreeAux]
  | fuel + 1, x :: y :: rest, hlen => by
      unfold sumOptTreeAux
      have hlen' : (sumOptPairPass k (x :: y :: rest)).length ≤ 2 ^ fuel := by
        have hp := sumOptPairPass_len k (x :: y :: rest)
        simp only [Nat.pow_succ] at hlen; omega
      rw [optHyperGet_sumOptTreeAux k m fuel _ hlen', sumOptPairPass_sum]

theorem hyperGet_sumOptTree (k : Nat) (xs : List (Option (Hyper k Int))) (m : Nat) (hlen : xs.length ≤ 256) :
    hyperGet k (sumOptTree k xs) m = (xs.map (optHyperGet k · m)).sum := by
  have h1 := optHyperGet_sumOptTreeAux k m 8 xs (by simpa using hlen)
  unfold sumOptTree
  cases h : sumOptTreeAux k 8 xs with
  | none =>
      rw [h] at h1; simpa [optHyperGet, hyperGet_hyperReplicate] using h1
  | some v =>
      rw [h] at h1; exact h1

theorem pqSqDist_symm (c1 c2 : Int × Int × Int × Int) : pqSqDist c1 c2 = pqSqDist c2 c1 := by
  unfold pqSqDist
  refine Prod.ext ?_ ?_ <;> ring

theorem isSubmask_zero : ∀ (k m : Nat), isSubmask k m 0 = true
  | 0, _ => rfl
  | k + 1, m => by
      unfold isSubmask
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      by_cases hlt : m < 2 ^ k
      · simp only [hlt, hpos, ↓reduceIte, decide_true, Bool.true_and]
        exact isSubmask_zero k m
      · simp only [hlt, hpos, ↓reduceIte]
        exact isSubmask_zero k (m - 2 ^ k)

theorem checkOneCong_spec (c : CongRec) (h : checkOneCong c = true) :
    0 < c.1 ∧
    (∀ i ∈ unpackVerts c.1 c.2.1, i < 19) ∧
    (∀ i ∈ unpackVerts c.1 c.2.2.1, i < 19) ∧
    c.2.2.2.1 = listMask (unpackVerts c.1 c.2.1) ∧
    c.2.2.2.2.1 = listMask (unpackVerts c.1 c.2.2.1) ∧
    0 < c.2.2.2.1 ∧ c.2.2.2.1 < 524288 ∧
    0 < c.2.2.2.2.1 ∧ c.2.2.2.2.1 < 524288 ∧
    (∀ a < c.1, ∀ b < a,
      distClass ((unpackVerts c.1 c.2.1).getD a 0) ((unpackVerts c.1 c.2.1).getD b 0) =
      distClass ((unpackVerts c.1 c.2.2.1).getD a 0) ((unpackVerts c.1 c.2.2.1).getD b 0)) := by
  unfold checkOneCong at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, _⟩, _⟩, hU⟩, hV⟩, hum⟩, hvm⟩, hum0⟩, humlt⟩, hvm0⟩, hvmlt⟩, hdist⟩
  exact ⟨hk, hU, hV, hum, hvm, hum0, humlt, hvm0, hvmlt, hdist⟩

private lemma hyperGet_scatterRawBucketInto (b m : Nat) (hm : m < 4096) :
    ∀ (L : List (Nat × Int)) (acc : Hyper 12 Int),
      hyperGet 12 (scatterRawBucketInto b acc L) m =
        hyperGet 12 acc m + (L.map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum
  | [], acc => by simp [scatterRawBucketInto]
  | p :: rest, acc => by
      unfold scatterRawBucketInto
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have ih := hyperGet_scatterRawBucketInto b m hm rest
      unfold scatterRawBucketInto at ih
      rw [ih]
      by_cases hdiv : p.1 / 4096 = b
      · have hbeq : (p.1 / 4096 == b) = true := by simp [hdiv]
        simp only [hbeq, ↓reduceIte]
        rw [hyperGet_hyperAddAt 12 (p.1 % 4096) p.2 acc m (Nat.mod_lt _ (by decide)) (by simpa using hm)]
        split_ifs <;> omega
      · have hbeq : (p.1 / 4096 == b) = false := by simp [hdiv]
        simp [hbeq, hdiv]

private lemma hyperGet_scatterCongInto (b m : Nat) (hm : m < 4096) :
    ∀ (ch : List CongRec) (acc : Hyper 12 Int),
      hyperGet 12 (scatterCongInto b acc ch) m =
        hyperGet 12 acc m + ((congTermsOf ch).map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum
  | [], acc => by simp [scatterCongInto, congTermsOf]
  | c :: rest, acc => by
      unfold scatterCongInto
      simp only [List.foldl_cons]
      have ih := hyperGet_scatterCongInto b m hm rest
      unfold scatterCongInto at ih
      rw [ih]
      have hct : ((congTermsOf (c :: rest)).map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum =
          (if c.2.2.2.1 / 4096 = b ∧ c.2.2.2.1 % 4096 = m then c.2.2.2.2.2 else 0) +
          (if c.2.2.2.2.1 / 4096 = b ∧ c.2.2.2.2.1 % 4096 = m then -c.2.2.2.2.2 else 0) +
          ((congTermsOf rest).map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum := by
        simp only [congTermsOf, List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hct]
      have hstep1 : ∀ (a : Hyper 12 Int) (mask : Nat) (wt : Int),
          hyperGet 12 (if mask / 4096 == b then hyperAddAt 12 (mask % 4096) wt a else a) m =
          hyperGet 12 a m + if mask / 4096 = b ∧ mask % 4096 = m then wt else 0 := by
        intro a mask wt
        by_cases hdiv : mask / 4096 = b
        · have hbeq : (mask / 4096 == b) = true := by simp [hdiv]
          simp only [hbeq, ↓reduceIte]
          rw [hyperGet_hyperAddAt 12 (mask % 4096) wt a m (Nat.mod_lt _ (by decide)) (by simpa using hm)]
          split_ifs <;> omega
        · have hbeq : (mask / 4096 == b) = false := by simp [hdiv]
          simp [hbeq, hdiv]
      rw [hstep1 _ c.2.2.2.2.1 (-c.2.2.2.2.2), hstep1 acc c.2.2.2.1 c.2.2.2.2.2]; omega

private lemma hyperGet_scatterGuardedCongInto (b m : Nat) (hm : m < 4096) (acc : Hyper 12 Int) (g : CongChunk)
    (hg : checkOneCongChunk g = true) :
    hyperGet 12 (scatterGuardedCongInto b acc g) m =
      hyperGet 12 acc m + ((congTermsOf g.2.2.2).map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum := by
  unfold scatterGuardedCongInto
  by_cases hhit : (b == g.1 || (decide (g.2.1 ≤ b) && decide (b ≤ g.2.2.1))) = true
  · simp only [hhit, ↓reduceIte]
    exact hyperGet_scatterCongInto b m hm g.2.2.2 acc
  · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
    have hnot : b ≠ g.1 ∧ ¬ (g.2.1 ≤ b ∧ b ≤ g.2.2.1) := by
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, not_or] at hhit
      exact hhit
    have hall : ∀ c ∈ g.2.2.2, c.2.2.2.1 / 4096 ≠ b ∧ c.2.2.2.2.1 / 4096 ≠ b := by
      intro c hc
      have hchk := List.all_eq_true.mp hg c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, hu⟩, hv1⟩, hv2⟩
      exact ⟨by omega, by omega⟩
    have hzero : ∀ L : List CongRec, (∀ c ∈ L, c.2.2.2.1 / 4096 ≠ b ∧ c.2.2.2.2.1 / 4096 ≠ b) →
        ((congTermsOf L).map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum = 0 := by
      intro L hL; induction L with
      | nil => simp [congTermsOf]
      | cons c rest ih =>
          have hc := hL c (List.mem_cons_self ..)
          unfold congTermsOf at ih ⊢
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
          simp [hc.1, hc.2]
    rw [hzero g.2.2.2 hall, add_zero]

theorem hyperGet_rawBucketHyper (hchunks : ∀ g ∈ allCongChunks, checkOneCongChunk g = true)
    (b m : Nat) (hm : m < 4096) :
    hyperGet 12 (rawBucketHyper b) m =
      (rawTermList.map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum := by
  have hfold_cs : ∀ (cs : List CongChunk) (acc : Hyper 12 Int), (∀ g ∈ cs, checkOneCongChunk g = true) →
      hyperGet 12 (cs.foldl (scatterGuardedCongInto b) acc) m =
      hyperGet 12 acc m + ((congTermsOf (cs.map fun g => g.2.2.2).flatten).map fun p =>
        if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum := by
    intro cs; induction cs with
    | nil => intro acc _; simp [congTermsOf]
    | cons g rest ih =>
        intro acc hcs
        simp only [List.foldl_cons, List.map_cons, List.flatten_cons, congTermsOf,
          List.flatMap_append, List.map_append, List.sum_append] at ih ⊢
        rw [ih _ (fun x hx => hcs x (List.mem_cons_of_mem _ hx)),
            hyperGet_scatterGuardedCongInto b m hm acc g (hcs g (List.mem_cons_self ..))]
        simp only [congTermsOf]; omega
  unfold rawBucketHyper
  dsimp only []
  rw [hfold_cs allCongChunks _ hchunks,
      hyperGet_scatterRawBucketInto b m hm pairTermList _,
      hyperGet_scatterRawBucketInto b m hm vertTerms _,
      hyperGet_hyperReplicate 0 12 m]
  change 0 + _ + _ + _ = ((vertTerms ++ pairTermList ++ congTermsOf (allCongChunks.map fun g => g.2.2.2).flatten).map fun p =>
    if p.1 / 4096 = b ∧ p.1 % 4096 = m then p.2 else 0).sum
  simp only [List.map_append, List.sum_append]; omega

theorem hyperGet_triHyperShard_false (hi lo : Nat) (hhi : hi < 128) (hlo : lo < 4096)
    (hno : ∀ tm ∈ unitTriMasks, isSubmask 19 (hi * 4096 + lo) tm = false) :
    hyperGet 12 (hyperSosOr 12 (triHyperShard hi)) lo = false := by
  refine hyperGet_hyperSosOr_false 12 _ lo (by simpa using hlo) fun t ht hsub_lo => ?_
  have hfold : ∀ (ts : List Nat) (acc : Hyper 12 Bool),
      hyperGet 12 acc t = false →
      (∀ tm ∈ ts, isSubmask 7 hi (tm / 4096) = true → tm % 4096 ≠ t) →
      hyperGet 12 (ts.foldl (fun a tm =>
        if isSubmask 7 hi (tm / 4096) then hyperOrAt 12 (tm % 4096) a else a) acc) t = false := by
    intro ts; induction ts with
    | nil => intro acc hacc _; exact hacc
    | cons tm rest ih =>
        intro acc hacc hne
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        by_cases hsub_hi : isSubmask 7 hi (tm / 4096) = true
        · simp only [hsub_hi, ↓reduceIte]
          rw [hyperGet_hyperOrAt 12 (tm % 4096) acc t (Nat.mod_lt _ (by decide)) ht]
          have hneq : t ≠ tm % 4096 := Ne.symm (hne tm (List.mem_cons_self ..) hsub_hi)
          simp [hneq, hacc]
        · simp [hsub_hi, hacc]
  refine hfold unitTriMasks _ (hyperGet_hyperReplicate false 12 t) fun tm htm hsub_hi heq => ?_
  have htm_lt : tm < 524288 := by
    have hall : unitTriMasks.all (fun x => decide (x < 524288)) = true := by rfl
    exact of_decide_eq_true ((List.all_eq_true.mp hall) tm htm)
  have hm_lt : hi * 4096 + lo < 2 ^ (7 + 12) := by omega
  have his := isSubmask_add 7 12 (hi * 4096 + lo) tm hm_lt (by simpa using htm_lt)
  have hdiv : (hi * 4096 + lo) / 2 ^ 12 = hi := by omega
  have hmod : (hi * 4096 + lo) % 2 ^ 12 = lo := by omega
  rw [hdiv, hmod] at his
  have htrue : isSubmask 19 (hi * 4096 + lo) tm = true := by
    have : 2 ^ 12 = 4096 := by decide
    rw [show (19 : Nat) = 7 + 12 from rfl, his, this, hsub_hi, heq, hsub_lo]; rfl
  have hfalse := hno tm htm
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse

theorem evalTerms_le_bInt_of_hyper
    (hchunks : ∀ g ∈ allCongChunks, checkOneCongChunk g = true)
    (hagg : ∀ b < 128, hyperBeqInt 12 (rawBucketHyper b) (aggBucketHyper b) = true)
    (hsh : ∀ hi < 128, checkShardHyper hi = true)
    (hraw_lt : ∀ p ∈ rawTermList, p.1 < 524288)
    (m : Nat) (hm : m < 524288)
    (hno : ∀ tm ∈ unitTriMasks, isSubmask 19 m tm = false) :
    evalTerms 19 rawTermList m ≤ bInt := by
  set hi := m / 4096
  set lo := m % 4096
  have hhi : hi < 128 := by omega
  have hlo : lo < 4096 := Nat.mod_lt m (by decide)
  have hm_eq : hi * 4096 + lo = m := by omega
  have hsh_hi := hsh hi hhi
  unfold checkShardHyper at hsh_hi
  by_cases hhitri : hasHiTri hi = true
  · exfalso
    unfold hasHiTri at hhitri
    rw [List.any_eq_true] at hhitri
    rcases hhitri with ⟨tm, htm, hchk_tm⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk_tm
    have htm_lt : tm < 524288 := by
      have hall : unitTriMasks.all (fun x => decide (x < 524288)) = true := by rfl
      exact of_decide_eq_true ((List.all_eq_true.mp hall) tm htm)
    have his := isSubmask_add 7 12 m tm (by simpa using hm) (by simpa using htm_lt)
    have h4096 : (2 ^ 12 : Nat) = 4096 := by decide
    have htrue : isSubmask 19 m tm = true := by
      rw [show (19 : Nat) = 7 + 12 from rfl, his, h4096,
          show m / 4096 = hi from rfl, show m % 4096 = lo from rfl,
          hchk_tm.1, hchk_tm.2, isSubmask_zero 12 lo]; rfl
    have hfalse := hno tm htm
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  simp only [hhitri, Bool.false_eq_true, ↓reduceIte] at hsh_hi
  have hchk := hyperAll_eq_true (fun x => x) 12 _ hsh_hi lo (by simpa using hlo)
  rw [hyperGet_hyperZip] at hchk
  have htri : hyperGet 12 (hyperSosOr 12 (triHyperShard hi)) lo = false := by
    refine hyperGet_triHyperShard_false hi lo hhi hlo ?_
    rw [hm_eq]; exact hno
  rw [htri, Bool.false_or] at hchk
  have hle : hyperGet 12 (hyperSosInt 12 (shardBucketHyper hi)) lo ≤ bInt := of_decide_eq_true hchk
  suffices hscore : hyperGet 12 (hyperSosInt 12 (shardBucketHyper hi)) lo = evalTerms 19 rawTermList m by
    omega
  rw [hyperGet_hyperSosInt 12 _ lo (by simpa using hlo)]
  have hsh_get : ∀ t < 4096,
      hyperGet 12 (shardBucketHyper hi) t =
        (rawTermList.map fun p => if isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t then p.2 else 0).sum := by
    intro t ht
    unfold shardBucketHyper
    rw [hyperGet_sumOptTree 12 _ t (by simp)]
    have hmap : ∀ b < 128,
        optHyperGet 12 (if isSubmask 7 hi b then some (aggBucketHyper b) else none) t =
          if isSubmask 7 hi b then
            (rawTermList.map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = t then p.2 else 0).sum
          else 0 := by
      intro b hb
      split_ifs with hsub
      · simp only [optHyperGet]
        rw [← hyperBeqInt_eq_true 12 _ _ (hagg b hb) t (by simpa using ht)]
        exact hyperGet_rawBucketHyper hchunks b t ht
      · rfl
    have hsum_range : ∀ (n : Nat) (f : Nat → Int),
        ((List.range n).map f).sum = ∑ b ∈ Finset.range n, f b := by
      intro n f; induction n with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, Finset.sum_range_succ, ih]
    have hsum1 : (((List.range 128).map fun b =>
        if isSubmask 7 hi b then some (aggBucketHyper b) else none).map (optHyperGet 12 · t)).sum =
        ∑ b ∈ Finset.range 128, if isSubmask 7 hi b then
          (rawTermList.map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = t then p.2 else 0).sum else 0 := by
      rw [List.map_map, hsum_range 128]
      refine Finset.sum_congr rfl fun b hb => hmap b (Finset.mem_range.mp hb)
    rw [hsum1]
    have hswap : ∀ L : List (Nat × Int), (∀ p ∈ L, p.1 < 524288) →
        (∑ b ∈ Finset.range 128, if isSubmask 7 hi b then
          (L.map fun p => if p.1 / 4096 = b ∧ p.1 % 4096 = t then p.2 else 0).sum else 0) =
        (L.map fun p => if isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t then p.2 else 0).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp : p.1 < 524288 := hL p (List.mem_cons_self ..)
          have hdiv : p.1 / 4096 < 128 := by omega
          have hsplit : (∑ b ∈ Finset.range 128, if isSubmask 7 hi b then
              (if p.1 / 4096 = b ∧ p.1 % 4096 = t then p.2 else 0) +
              (rest.map fun q => if q.1 / 4096 = b ∧ q.1 % 4096 = t then q.2 else 0).sum else 0) =
              (∑ b ∈ Finset.range 128, if isSubmask 7 hi b then (if p.1 / 4096 = b ∧ p.1 % 4096 = t then p.2 else 0) else 0) +
              (∑ b ∈ Finset.range 128, if isSubmask 7 hi b then (rest.map fun q => if q.1 / 4096 = b ∧ q.1 % 4096 = t then q.2 else 0).sum else 0) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> omega
          rw [hsplit, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          congr 1
          rw [Finset.sum_eq_single (p.1 / 4096)]
          · by_cases hs : isSubmask 7 hi (p.1 / 4096) = true <;> by_cases hmt : p.1 % 4096 = t <;> simp [hs, hmt]
          · intro b _ hne
            have hne' : ¬ (p.1 / 4096 = b ∧ p.1 % 4096 = t) := fun h => hne h.1.symm
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_range.mpr hdiv) hnot
    exact hswap rawTermList hraw_lt
  have h1 : (∑ t ∈ Finset.range (2 ^ 12), if isSubmask 12 lo t then hyperGet 12 (shardBucketHyper hi) t else 0) =
      ∑ t ∈ Finset.range 4096, if isSubmask 12 lo t then
        (rawTermList.map fun p => if isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t then p.2 else 0).sum else 0 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    split_ifs with hs
    · exact hsh_get t (Finset.mem_range.mp ht)
    · rfl
  rw [h1]
  have hswap2 : ∀ L : List (Nat × Int), (∀ p ∈ L, p.1 < 524288) →
      (∑ t ∈ Finset.range 4096, if isSubmask 12 lo t then
        (L.map fun p => if isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t then p.2 else 0).sum else 0) =
      evalTerms 19 L m := by
    intro L hL; induction L with
    | nil => simp [evalTerms]
    | cons p rest ih =>
        unfold evalTerms at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        have hp : p.1 < 524288 := hL p (List.mem_cons_self ..)
        have hsplit : (∑ t ∈ Finset.range 4096, if isSubmask 12 lo t then
            (if isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t then p.2 else 0) +
            (rest.map fun q => if isSubmask 7 hi (q.1 / 4096) = true ∧ q.1 % 4096 = t then q.2 else 0).sum else 0) =
            (∑ t ∈ Finset.range 4096, if isSubmask 12 lo t then (if isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t then p.2 else 0) else 0) +
            (∑ t ∈ Finset.range 4096, if isSubmask 12 lo t then (rest.map fun q => if isSubmask 7 hi (q.1 / 4096) = true ∧ q.1 % 4096 = t then q.2 else 0).sum else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> omega
        rw [hsplit, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
        have hhead : (∑ t ∈ Finset.range 4096, if isSubmask 12 lo t then
            (if isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t then p.2 else 0) else 0) =
            if isSubmask 19 m p.1 then p.2 else 0 := by
          have hmod : p.1 % 4096 < 4096 := Nat.mod_lt _ (by decide)
          rw [Finset.sum_eq_single (p.1 % 4096)]
          · have his := isSubmask_add 7 12 m p.1 (by simpa using hm) (by simpa using hp)
            have h4096 : (2 ^ 12 : Nat) = 4096 := by decide
            rw [show (19 : Nat) = 7 + 12 from rfl, his, h4096]
            rw [show m / 4096 = hi from rfl, show m % 4096 = lo from rfl]
            cases isSubmask 7 hi (p.1 / 4096) <;> cases isSubmask 12 lo (p.1 % 4096) <;>
              simp only [Bool.and_true, Bool.and_false,
                Bool.false_eq_true, and_true, eq_self, ↓reduceIte]
          · intro t _ hne
            have hne' : ¬ (isSubmask 7 hi (p.1 / 4096) = true ∧ p.1 % 4096 = t) := fun h => hne h.2.symm
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_range.mpr hmod) hnot
        rw [hhead]
  exact hswap2 rawTermList hraw_lt

end C100a
