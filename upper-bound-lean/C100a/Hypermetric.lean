module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic
import C100a.PlaneGeom

/-!
# Pointwise Hypermetric Inequality for `{0, 1}` Indicator Functions (`C_100a v2`)

For any finite index set `Fin m`, integer weights `b : Fin m → ℤ`, and `{0, 1}`-valued
indicator `ind : Fin m → ℝ` (`∀ i, ind i = 0 ∨ ind i = 1`), the weighted sum
`S = ∑ i, (b i : ℝ) * ind i` is an integer, hence `0 ≤ S * (S - 1)`.
Expanding `S^2 - S` using `ind i ^ 2 = ind i` yields:
`0 ≤ ∑ i, ((b i * (b i - 1) : ℤ) : ℝ) * ind i + ∑ i, ∑ j with i < j, (2 * (b i * b j : ℤ) : ℝ) * (ind i * ind j)`.
-/

@[expose] public section

namespace C100a

/-- Every integer `z : ℤ` satisfies `0 ≤ z * (z - 1)`. -/
lemma int_mul_sub_one_nonneg (z : ℤ) : (0 : ℤ) ≤ z * (z - 1) := by
  rcases le_or_gt z 0 with h | h
  · have : z - 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h this
  · have : 0 ≤ z - 1 := by omega
    exact mul_nonneg (by omega) this

/-- Pointwise hypermetric inequality on any `{0, 1}` indicator `ind : Fin m → ℝ`:
for arbitrary integer weights `b : Fin m → ℤ`,
`0 ≤ ∑ i, (b i * (b i - 1) : ℝ) * ind i + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (2 * b i * b j : ℝ) * (ind i * ind j)`. -/
theorem hypermetric_pointwise {m : ℕ} (b : Fin m → ℤ) (ind : Fin m → ℝ)
    (hind : ∀ i : Fin m, ind i = 0 ∨ ind i = 1) :
    (0 : ℝ) ≤ ∑ i : Fin m, ((b i * (b i - 1) : ℤ) : ℝ) * ind i +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((2 * b i * b j : ℤ) : ℝ) * (ind i * ind j) := by
  let indZ : Fin m → ℤ := fun i => if ind i = 1 then 1 else 0
  have hind_cast : ∀ i : Fin m, ((indZ i : ℤ) : ℝ) = ind i := by
    intro i
    rcases hind i with h0 | h1
    · simp [indZ, h0]
    · simp [indZ, h1]
  have hind_sq : ∀ i : Fin m, ind i * ind i = ind i := by
    intro i
    rcases hind i with h | h <;> simp [h]
  let S : ℤ := ∑ i : Fin m, b i * indZ i
  have hS_nn : (0 : ℝ) ≤ ((S * (S - 1) : ℤ) : ℝ) := by
    exact_mod_cast int_mul_sub_one_nonneg S
  have hS_real : (S : ℝ) = ∑ i : Fin m, (b i : ℝ) * ind i := by
    dsimp [S]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by rw [hind_cast i]
  have hsq_expand : (S : ℝ) * (S : ℝ) =
      ∑ i : Fin m, ((b i * b i : ℤ) : ℝ) * ind i +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((2 * b i * b j : ℤ) : ℝ) * (ind i * ind j) := by
    rw [hS_real, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ i : Fin m,
        ∑ j : Fin m, ((b i : ℝ) * ind i) * ((b j : ℝ) * ind j) =
        ((b i * b i : ℤ) : ℝ) * ind i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), ((b i : ℝ) * ind i) * ((b j : ℝ) * ind j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), ((b i : ℝ) * ind i) * ((b j : ℝ) * ind j) := by
      intro i
      have hpart : (Finset.univ : Finset (Fin m)) =
          {i} ∪ (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hgt)
      have hd1 : Disjoint ({i} : Finset (Fin m))
          (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
        rw [Finset.disjoint_left]
        intro x hx h2
        rw [Finset.mem_singleton] at hx; subst hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        exact lt_irrefl _ (h2.elim id id)
      have hd2 : Disjoint (Finset.univ.filter (fun j : Fin m => i < j))
          (Finset.univ.filter (fun j : Fin m => j < i)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        exact lt_asymm a b
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      have hdiag : ((b i : ℝ) * ind i) * ((b i : ℝ) * ind i) = ((b i * b i : ℤ) : ℝ) * ind i := by
        push_cast
        calc (b i : ℝ) * ind i * ((b i : ℝ) * ind i)
            = (b i : ℝ) * (b i : ℝ) * (ind i * ind i) := by ring
          _ = (b i : ℝ) * (b i : ℝ) * ind i := by rw [hind_sq i]
      rw [hdiag]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsym : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i),
          ((b i : ℝ) * ind i) * ((b j : ℝ) * ind j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          ((b i : ℝ) * ind i) * ((b j : ℝ) * ind j) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsym]
    have h2 : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          ((b i : ℝ) * ind i) * ((b j : ℝ) * ind j) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          ((b i : ℝ) * ind i) * ((b j : ℝ) * ind j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          ((2 * b i * b j : ℤ) : ℝ) * (ind i * ind j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    linarith
  have hS_sub : ((S * (S - 1) : ℤ) : ℝ) =
      ∑ i : Fin m, ((b i * (b i - 1) : ℤ) : ℝ) * ind i +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((2 * b i * b j : ℤ) : ℝ) * (ind i * ind j) := by
    rw [Int.cast_mul, Int.cast_sub, Int.cast_one]
    have h1 : (S : ℝ) * ((S : ℝ) - 1) = (S : ℝ) * (S : ℝ) - (S : ℝ) := by ring
    rw [h1, hsq_expand, hS_real]
    have hdiag_sub : ∑ i : Fin m, ((b i * b i : ℤ) : ℝ) * ind i - ∑ i : Fin m, (b i : ℝ) * ind i =
        ∑ i : Fin m, ((b i * (b i - 1) : ℤ) : ℝ) * ind i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    linarith
  linarith

end C100a
