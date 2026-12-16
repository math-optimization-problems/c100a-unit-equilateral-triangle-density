module

public import C100a.SwarShardSound
import Mathlib.Tactic

/-!
# Soundness of `checkSwarShard12` and `checkAggShard` (`C_100a v2.1`)
-/

@[expose] public section

namespace C100a

/-! ## 1. `mergeWMAux` / `mergeAllWM` Raw-Sum & Sortedness -/

theorem wmRawP_append (xs ys : List (Nat × Nat × Nat)) (k : Nat) :
    wmRawP (xs ++ ys) k = wmRawP xs k + wmRawP ys k := by simp [wmRawP]

theorem wmRawN_append (xs ys : List (Nat × Nat × Nat)) (k : Nat) :
    wmRawN (xs ++ ys) k = wmRawN xs k + wmRawN ys k := by simp [wmRawN]

private theorem pairwise_fst_cons {e : Nat × Nat × Nat} {r : List (Nat × Nat × Nat)} :
    ((e :: r).map Prod.fst).Pairwise (· < ·) ↔ (∀ x ∈ r, e.1 < x.1) ∧ (r.map Prod.fst).Pairwise (· < ·) := by
  simp [List.pairwise_cons]

theorem mergeWMAux_props : ∀ (f : Nat) (xs ys : List (Nat × Nat × Nat)),
    (∀ k, wmRawP (mergeWMAux f xs ys) k = wmRawP xs k + wmRawP ys k ∧
          wmRawN (mergeWMAux f xs ys) k = wmRawN xs k + wmRawN ys k) ∧
    (mergeWMAux f xs ys).length ≤ xs.length + ys.length ∧
    (∀ e ∈ mergeWMAux f xs ys, ∃ x ∈ xs ++ ys, e.1 = x.1) ∧
    (xs.length + ys.length ≤ f → (xs.map Prod.fst).Pairwise (· < ·) → (ys.map Prod.fst).Pairwise (· < ·) →
      ((mergeWMAux f xs ys).map Prod.fst).Pairwise (· < ·))
  | 0, xs, ys => ⟨fun k => ⟨wmRawP_append xs ys k, wmRawN_append xs ys k⟩, by simp [mergeWMAux],
      fun e he => ⟨e, he, rfl⟩, fun hlen _ _ => by cases xs <;> cases ys <;> simp [mergeWMAux] at hlen ⊢⟩
  | _ + 1, [], ys => ⟨fun k => by simp [mergeWMAux, wmRawP, wmRawN], by simp [mergeWMAux],
      fun e he => ⟨e, he, rfl⟩, fun _ _ hy => hy⟩
  | _ + 1, x :: xs, [] => ⟨fun k => by simp [mergeWMAux, wmRawP, wmRawN], by simp [mergeWMAux],
      fun e he => ⟨e, by simpa [mergeWMAux] using he, rfl⟩, fun _ hx _ => hx⟩
  | f + 1, (k1, p1, n1) :: xs, (k2, p2, n2) :: ys => by
      simp only [mergeWMAux]
      split_ifs with heq hlt
      · have hk : k1 = k2 := beq_iff_eq.mp heq; subst hk
        obtain ⟨hr, hl, hm, hp⟩ := mergeWMAux_props f xs ys
        refine ⟨fun k => by have := hr k; simp only [wmRawP, wmRawN, List.map_cons, List.sum_cons] at this ⊢; split_ifs <;> omega,
          by simp at hl ⊢; omega,
          fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨(k1, p1, n1), by simp, rfl⟩
            · obtain ⟨x, hx, hxk⟩ := hm e he'; exact ⟨x, by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto, hxk⟩,
          fun hlen hpx hpy => by
            rw [pairwise_fst_cons] at hpx hpy ⊢
            refine ⟨fun e he => ?_, hp (by simp at hlen; omega) hpx.2 hpy.2⟩
            obtain ⟨x, hx, hxk⟩ := hm e he; rw [hxk]
            rcases List.mem_append.mp hx with h1 | h2; exact hpx.1 x h1; exact hpy.1 x h2⟩
      · obtain ⟨hr, hl, hm, hp⟩ := mergeWMAux_props f xs ((k2, p2, n2) :: ys)
        refine ⟨fun k => by have := hr k; simp only [wmRawP, wmRawN, List.map_cons, List.sum_cons] at this ⊢; omega,
          by simp at hl ⊢; omega,
          fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨(k1, p1, n1), by simp, rfl⟩
            · obtain ⟨x, hx, hxk⟩ := hm e he'; exact ⟨x, by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto, hxk⟩,
          fun hlen hpx hpy => by
            rw [pairwise_fst_cons] at hpx hpy ⊢
            refine ⟨fun e he => ?_, hp (by simp at hlen ⊢; omega) hpx.2 (pairwise_fst_cons.mpr hpy)⟩
            obtain ⟨x, hx, hxk⟩ := hm e he; rw [hxk]
            rcases List.mem_append.mp hx with h1 | h2
            · exact hpx.1 x h1
            · rcases List.mem_cons.mp h2 with rfl | h2'; exact hlt; exact lt_trans hlt (hpy.1 x h2')⟩
      · have hgt : k2 < k1 := by have : k1 ≠ k2 := fun hc => heq (beq_iff_eq.mpr hc); omega
        obtain ⟨hr, hl, hm, hp⟩ := mergeWMAux_props f ((k1, p1, n1) :: xs) ys
        refine ⟨fun k => by have := hr k; simp only [wmRawP, wmRawN, List.map_cons, List.sum_cons] at this ⊢; omega,
          by simp at hl ⊢; omega,
          fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨(k2, p2, n2), by simp, rfl⟩
            · obtain ⟨x, hx, hxk⟩ := hm e he'; exact ⟨x, by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto, hxk⟩,
          fun hlen hpx hpy => by
            rw [pairwise_fst_cons] at hpx hpy ⊢
            refine ⟨fun e he => ?_, hp (by simp at hlen ⊢; omega) (pairwise_fst_cons.mpr hpx) hpy.2⟩
            obtain ⟨x, hx, hxk⟩ := hm e he; rw [hxk]
            rcases List.mem_append.mp hx with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'; exact hgt; exact lt_trans hgt (hpx.1 x h1')
            · exact hpy.1 x h2⟩

theorem mergeAllWM_props (ls : List (List (Nat × Nat × Nat))) :
    (∀ k, wmRawP (mergeAllWM ls) k = wmRawP ls.flatten k ∧
          wmRawN (mergeAllWM ls) k = wmRawN ls.flatten k) ∧
    (mergeAllWM ls).length ≤ ls.flatten.length ∧
    (∀ e ∈ mergeAllWM ls, ∃ x ∈ ls.flatten, e.1 = x.1) ∧
    (ls.flatten.length ≤ 16384 → (∀ s ∈ ls, (s.map Prod.fst).Pairwise (· < ·)) →
      ((mergeAllWM ls).map Prod.fst).Pairwise (· < ·)) := by
  have hpairs : ∀ (ms : List (List (Nat × Nat × Nat))),
      (∀ k, wmRawP (mergePairsWM ms).flatten k = wmRawP ms.flatten k ∧
            wmRawN (mergePairsWM ms).flatten k = wmRawN ms.flatten k) ∧
      (mergePairsWM ms).flatten.length ≤ ms.flatten.length ∧
      (∀ e ∈ (mergePairsWM ms).flatten, ∃ x ∈ ms.flatten, e.1 = x.1) ∧
      (ms.flatten.length ≤ 16384 → (∀ s ∈ ms, (s.map Prod.fst).Pairwise (· < ·)) →
        ∀ s ∈ mergePairsWM ms, (s.map Prod.fst).Pairwise (· < ·)) := by
    intro ms; induction ms using mergePairsWM.induct with
    | case1 => exact ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun e h => ⟨e, h, rfl⟩, fun _ _ _ h => by simp [mergePairsWM] at h⟩
    | case2 a => exact ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun e h => ⟨e, h, rfl⟩, fun _ hp s hs => by simp [mergePairsWM] at hs; subst hs; exact hp _ (by simp)⟩
    | case3 a b r ih =>
        obtain ⟨mr, ml, mm, mp⟩ := mergeWMAux_props 16384 a b
        obtain ⟨rr, rl, rm, rp⟩ := ih
        refine ⟨fun k => by simp only [mergePairsWM, List.flatten_cons, wmRawP_append, wmRawN_append, mergeWM]; have := mr k; have := rr k; omega,
          by simp only [mergePairsWM, List.flatten_cons, List.length_append, mergeWM] at rl ⊢; omega,
          fun e he => by
            simp only [mergePairsWM, List.flatten_cons, List.mem_append, mergeWM] at he ⊢
            rcases he with h1 | h2
            · obtain ⟨x, hx, hxk⟩ := mm e h1; rcases List.mem_append.mp hx with ha | hb; exact ⟨x, Or.inl ha, hxk⟩; exact ⟨x, Or.inr (Or.inl hb), hxk⟩
            · obtain ⟨x, hx, hxk⟩ := rm e h2; exact ⟨x, Or.inr (Or.inr hx), hxk⟩,
          fun hlen hpw s hs => by
            simp only [List.flatten_cons, List.length_append] at hlen
            simp only [mergePairsWM, List.mem_cons, mergeWM] at hs
            rcases hs with rfl | hr
            · exact mp (by omega) (hpw a (by simp)) (hpw b (by simp))
            · exact rp (by omega) (fun u hu => hpw u (by simp [hu])) s hr⟩
  have hfold : ∀ (ms : List (List (Nat × Nat × Nat))) (acc : List (Nat × Nat × Nat)),
      (∀ k, wmRawP (ms.foldl mergeWM acc) k = wmRawP acc k + wmRawP ms.flatten k ∧
            wmRawN (ms.foldl mergeWM acc) k = wmRawN acc k + wmRawN ms.flatten k) ∧
      (ms.foldl mergeWM acc).length ≤ acc.length + ms.flatten.length ∧
      (∀ e ∈ ms.foldl mergeWM acc, ∃ x ∈ acc ++ ms.flatten, e.1 = x.1) ∧
      (acc.length + ms.flatten.length ≤ 16384 → (acc.map Prod.fst).Pairwise (· < ·) →
        (∀ s ∈ ms, (s.map Prod.fst).Pairwise (· < ·)) → ((ms.foldl mergeWM acc).map Prod.fst).Pairwise (· < ·)) := by
    intro ms; induction ms with
    | nil => intro acc; exact ⟨fun _ => by simp [wmRawP, wmRawN], by simp, fun e h => ⟨e, by simpa using h, rfl⟩, fun _ ha _ => ha⟩
    | cons a r ih =>
        intro acc
        obtain ⟨mr, ml, mm, mp⟩ := mergeWMAux_props 16384 acc a
        obtain ⟨fr, fl, fm, fp⟩ := ih (mergeWM acc a)
        refine ⟨fun k => by simp only [List.foldl_cons, List.flatten_cons, wmRawP_append, wmRawN_append]; have := fr k; have := mr k; simp only [mergeWM] at *; omega,
          by simp only [List.foldl_cons, List.flatten_cons, List.length_append, mergeWM] at fl ⊢; omega,
          fun e he => by
            obtain ⟨x, hx, hxk⟩ := fm e he
            simp only [List.mem_append, List.flatten_cons] at hx ⊢
            rcases hx with h1 | h2
            · obtain ⟨y, hy, hyk⟩ := mm x h1; rcases List.mem_append.mp hy with ha | hb; exact ⟨y, Or.inl ha, hxk.trans hyk⟩; exact ⟨y, Or.inr (Or.inl hb), hxk.trans hyk⟩
            · exact ⟨x, Or.inr (Or.inr h2), hxk⟩,
          fun hlen ha hpw => by
            simp only [List.flatten_cons, List.length_append] at hlen
            exact fp (by simp only [mergeWM]; omega) (mp (by omega) ha (hpw a (by simp))) (fun s hs => hpw s (by simp [hs]))⟩
  have haux : ∀ (f : Nat) (ms : List (List (Nat × Nat × Nat))),
      (∀ k, wmRawP (mergeAllWMAux f ms) k = wmRawP ms.flatten k ∧
            wmRawN (mergeAllWMAux f ms) k = wmRawN ms.flatten k) ∧
      (mergeAllWMAux f ms).length ≤ ms.flatten.length ∧
      (∀ e ∈ mergeAllWMAux f ms, ∃ x ∈ ms.flatten, e.1 = x.1) ∧
      (ms.flatten.length ≤ 16384 → (∀ s ∈ ms, (s.map Prod.fst).Pairwise (· < ·)) →
        ((mergeAllWMAux f ms).map Prod.fst).Pairwise (· < ·)) := by
    intro f; induction f with
    | zero =>
        intro ms; cases ms with
        | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun _ h => by simp [mergeAllWMAux] at h, fun _ _ => List.Pairwise.nil⟩
        | cons a r => cases r with
            | nil => exact ⟨fun _ => by simp [mergeAllWMAux, wmRawP, wmRawN], by simp [mergeAllWMAux], fun e h => ⟨e, by simpa [mergeAllWMAux] using h, rfl⟩, fun _ hp => hp a (by simp)⟩
            | cons b r' =>
                obtain ⟨fr, fl, fm, fp⟩ := hfold (b :: r') a
                exact ⟨fun k => by simp only [mergeAllWMAux, List.flatten_cons, wmRawP_append, wmRawN_append] at *; exact fr k,
                  by simp only [mergeAllWMAux, List.flatten_cons, List.length_append] at *; exact fl,
                  fun e he => by simp only [mergeAllWMAux] at he; simpa [List.flatten_cons] using fm e he,
                  fun hlen hp => fp (by simpa [List.flatten_cons] using hlen) (hp a (by simp)) (fun s hs => hp s (by simp [hs]))⟩
    | succ f ih =>
        intro ms; cases ms with
        | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, le_rfl, fun _ h => by simp [mergeAllWMAux] at h, fun _ _ => List.Pairwise.nil⟩
        | cons a r => cases r with
            | nil => exact ⟨fun _ => by simp [mergeAllWMAux, wmRawP, wmRawN], by simp [mergeAllWMAux], fun e h => ⟨e, by simpa [mergeAllWMAux] using h, rfl⟩, fun _ hp => hp a (by simp)⟩
            | cons b r' =>
                obtain ⟨pr, pl, pm, pp⟩ := hpairs (a :: b :: r')
                obtain ⟨ir, il, im, ip⟩ := ih (mergePairsWM (a :: b :: r'))
                exact ⟨fun k => ⟨(ir k).1.trans (pr k).1, (ir k).2.trans (pr k).2⟩, le_trans il pl,
                  fun e he => by obtain ⟨x, hx, hxk⟩ := im e he; obtain ⟨y, hy, hyk⟩ := pm x hx; exact ⟨y, hy, hxk.trans hyk⟩,
                  fun hlen hp => ip (le_trans pl hlen) (pp hlen hp)⟩
  exact haux 10 ls

/-! ## 2. `groupByPfxAux` & `filterMergePfx` -/

private theorem wmRawP_reverse (xs : List (Nat × Nat × Nat)) (k : Nat) : wmRawP xs.reverse k = wmRawP xs k := by
  simp [wmRawP, List.map_reverse, List.sum_reverse]

private theorem wmRawN_reverse (xs : List (Nat × Nat × Nat)) (k : Nat) : wmRawN xs.reverse k = wmRawN xs k := by
  simp [wmRawN, List.map_reverse, List.sum_reverse]

theorem filterMergePfx_props (dSub pfx : Nat) (wm : List (Nat × Nat × Nat))
    (hpw : (wm.map Prod.fst).Pairwise (· < ·)) (hlen : wm.length ≤ 16384) :
    let res := filterMergePfx dSub pfx wm
    ((res.map Prod.fst).Pairwise (· < ·)) ∧
    (∀ e ∈ res, e.1 < 2 ^ dSub) ∧
    (∀ k < 2 ^ dSub,
      wmRawP res k = (wm.map fun e => if ((e.1 >>> dSub) &&& pfx) == (e.1 >>> dSub) && (e.1 &&& ((1 <<< dSub) - 1)) == k then e.2.1 else 0).sum ∧
      wmRawN res k = (wm.map fun e => if ((e.1 >>> dSub) &&& pfx) == (e.1 >>> dSub) && (e.1 &&& ((1 <<< dSub) - 1)) == k then e.2.2 else 0).sum) := by
  set maskSub := (1 <<< dSub) - 1
  have hmask_lt : ∀ x, x &&& maskSub < 2 ^ dSub := fun x => by
    dsimp only [maskSub]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have haux : ∀ (xs curAcc : List (Nat × Nat × Nat)) (curG : Int) (groups : List (List (Nat × Nat × Nat))),
      (xs.map Prod.fst).Pairwise (· < ·) →
      (curAcc.reverse.map Prod.fst).Pairwise (· < ·) →
      (∀ e ∈ curAcc, e.1 < 2 ^ dSub) →
      (∀ e ∈ xs, curG ≤ Int.ofNat (e.1 >>> dSub) ∧
        (Int.ofNat (e.1 >>> dSub) = curG → ∀ a ∈ curAcc, a.1 < e.1 &&& maskSub)) →
      (∀ g ∈ groups, (g.map Prod.fst).Pairwise (· < ·) ∧ ∀ e ∈ g, e.1 < 2 ^ dSub) →
      let out := groupByPfxAux dSub pfx maskSub curG curAcc groups xs
      out.flatten.length ≤ xs.length + curAcc.length + groups.flatten.length ∧
      (∀ g ∈ out, (g.map Prod.fst).Pairwise (· < ·) ∧ ∀ e ∈ g, e.1 < 2 ^ dSub) ∧
      (∀ k,
        wmRawP out.flatten k = wmRawP curAcc k + wmRawP groups.flatten k +
          (xs.map fun e => if ((e.1 >>> dSub) &&& pfx) == (e.1 >>> dSub) && (e.1 &&& maskSub) == k then e.2.1 else 0).sum ∧
        wmRawN out.flatten k = wmRawN curAcc k + wmRawN groups.flatten k +
          (xs.map fun e => if ((e.1 >>> dSub) &&& pfx) == (e.1 >>> dSub) && (e.1 &&& maskSub) == k then e.2.2 else 0).sum) := by
    intro xs; induction xs with
    | nil =>
        intro curAcc curG groups _ hca hcalt _ hgrp
        simp only [groupByPfxAux, List.isEmpty_iff, List.length_nil, Nat.zero_add, List.map_nil, List.sum_nil, add_zero]
        split_ifs with he
        · subst he; exact ⟨by simp, hgrp, fun k => by simp [wmRawP, wmRawN]⟩
        · refine ⟨by simp, fun g hg => ?_, fun k => by simp only [List.flatten_cons, wmRawP_append, wmRawN_append, wmRawP_reverse, wmRawN_reverse, and_self]⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨hca, fun e h => hcalt e (List.mem_reverse.mp h)⟩
          · exact hgrp g hg'
    | cons e r ih =>
        rcases e with ⟨k, p, n⟩
        intro curAcc curG groups hpw' hca hcalt hord hgrp
        rw [pairwise_fst_cons] at hpw'
        have hk_ord := hord (k, p, n) (List.mem_cons_self ..)
        simp only [groupByPfxAux]
        by_cases hkeep : ((k >>> dSub) &&& pfx) != (k >>> dSub)
        · have hkf : (((k >>> dSub) &&& pfx) == (k >>> dSub)) = false := by
            rw [bne_iff_ne] at hkeep; exact beq_false_of_ne hkeep
          simp only [hkeep, ↓reduceIte]
          obtain ⟨ol, og, oraw⟩ := ih curAcc curG groups hpw'.2 hca hcalt (fun x hx => hord x (List.mem_cons_of_mem _ hx)) hgrp
          exact ⟨by simp at ol ⊢; omega, og, fun m => by have := oraw m; simp only [List.map_cons, List.sum_cons, hkf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]; exact this⟩
        · have hkt : (((k >>> dSub) &&& pfx) == (k >>> dSub)) = true := by
            rw [bne_iff_ne, not_not] at hkeep; exact beq_iff_eq.mpr hkeep
          simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
          have hord_next : ∀ x ∈ r, Int.ofNat (k >>> dSub) ≤ Int.ofNat (x.1 >>> dSub) ∧
              (Int.ofNat (x.1 >>> dSub) = Int.ofNat (k >>> dSub) → k &&& maskSub < x.1 &&& maskSub) := fun x hx => by
            have hkx : k < x.1 := hpw'.1 x hx
            have hdiv_le : k / 2 ^ dSub ≤ x.1 / 2 ^ dSub := Nat.div_le_div_right hkx.le
            simp only [Nat.shiftRight_eq_div_pow, Int.ofNat_eq_natCast, Nat.cast_le, Nat.cast_inj]
            refine ⟨hdiv_le, fun heq => ?_⟩
            dsimp only [maskSub]; simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
            have h1 := Nat.div_add_mod k (2 ^ dSub); have h2 := Nat.div_add_mod x.1 (2 ^ dSub); rw [heq] at h2; omega
          by_cases hsame : Int.ofNat (k >>> dSub) == curG
          · have hsg : Int.ofNat (k >>> dSub) = curG := beq_iff_eq.mp hsame
            simp only [hsame, ↓reduceIte]
            have hca' : (((k &&& maskSub, p, n) :: curAcc).reverse.map Prod.fst).Pairwise (· < ·) := by
              rw [List.reverse_cons, List.map_append, List.pairwise_append]
              refine ⟨hca, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
              rcases List.mem_map.mp ha with ⟨e0, he0, rfl⟩
              exact hk_ord.2 hsg e0 (List.mem_reverse.mp he0)
            have hord' : ∀ x ∈ r, curG ≤ Int.ofNat (x.1 >>> dSub) ∧
                (Int.ofNat (x.1 >>> dSub) = curG → ∀ a ∈ (k &&& maskSub, p, n) :: curAcc, a.1 < x.1 &&& maskSub) := fun x hx => by
              have hn := hord_next x hx; refine ⟨by omega, fun heq a ha => ?_⟩
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact hn.2 (by omega)
              · exact lt_trans (hk_ord.2 hsg a ha') (hn.2 (by omega))
            obtain ⟨ol, og, oraw⟩ := ih ((k &&& maskSub, p, n) :: curAcc) curG groups hpw'.2 hca'
              (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha'; exact hmask_lt k; exact hcalt a ha') hord' hgrp
            refine ⟨by simp at ol ⊢; omega, og, fun m => ?_⟩
            have := oraw m; simp only [wmRawP, wmRawN, List.map_cons, List.sum_cons, hkt, Bool.true_and] at this ⊢; omega
          · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
            set groups' := if curAcc.isEmpty then groups else curAcc.reverse :: groups
            have hgrp' : ∀ g ∈ groups', (g.map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ g, a.1 < 2 ^ dSub := by
              dsimp only [groups']; split_ifs
              · exact hgrp
              · intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                · exact ⟨hca, fun a ha => hcalt a (List.mem_reverse.mp ha)⟩
                · exact hgrp g hg'
            have hgl' : groups'.flatten.length = curAcc.length + groups.flatten.length := by
              dsimp only [groups']; simp only [List.isEmpty_iff]; split_ifs with he
              · subst he; simp
              · simp
            have hgr' : ∀ m, wmRawP groups'.flatten m = wmRawP curAcc m + wmRawP groups.flatten m ∧
                wmRawN groups'.flatten m = wmRawN curAcc m + wmRawN groups.flatten m := fun m => by
              dsimp only [groups']; simp only [List.isEmpty_iff]; split_ifs with he
              · subst he; simp [wmRawP, wmRawN]
              · simp [wmRawP_append, wmRawN_append, wmRawP_reverse, wmRawN_reverse]
            obtain ⟨ol, og, oraw⟩ := ih [(k &&& maskSub, p, n)] (Int.ofNat (k >>> dSub)) groups' hpw'.2
              (List.pairwise_singleton _ _) (fun a ha => by simp at ha; subst ha; exact hmask_lt k)
              (fun x hx => ⟨(hord_next x hx).1, fun heq a ha => by simp at ha; subst ha; exact (hord_next x hx).2 heq⟩) hgrp'
            refine ⟨by simp [hgl'] at ol ⊢; omega, og, fun m => ?_⟩
            have h1 := oraw m; have h2 := hgr' m
            simp only [wmRawP, wmRawN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hkt, Bool.true_and] at h1 h2 ⊢
            omega
  obtain ⟨gl, gg, graw⟩ := haux wm [] (-1) [] hpw List.Pairwise.nil (fun _ h => by simp at h)
    (fun e _ => ⟨le_trans (by decide : (-1 : Int) ≤ 0) (Int.natCast_nonneg _), fun _ _ ha => by simp at ha⟩)
    (fun _ h => by simp at h)
  obtain ⟨mr, ml, mm, mp⟩ := mergeAllWM_props (groupByPfxAux dSub pfx maskSub (-1) [] [] wm)
  simp only [filterMergePfx]
  have hgl_le : (groupByPfxAux dSub pfx maskSub (-1) [] [] wm).flatten.length ≤ wm.length := by simpa using gl
  refine ⟨mp (le_trans hgl_le hlen) (fun g hg => (gg g hg).1), fun e he => ?_, fun k _ => ?_⟩
  · obtain ⟨x, hx, hxk⟩ := mm e he; rw [hxk]
    rcases List.mem_flatten.mp hx with ⟨g, hg, hxg⟩; exact (gg g hg).2 x hxg
  · have h1 := mr k; have h2 := graw k
    simp only [List.flatten_nil, wmRawP, wmRawN, List.map_nil, List.sum_nil, zero_add] at h1 h2 ⊢
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ## 3. `HTree`, `buildHTree`, `buildHTree2`, `htSosMSB`, `checkCSos2` -/

def htGet {α : Type} : (d : Nat) → HTree d α → Nat → α
  | 0, a, _ => a
  | d + 1, (t0, t1), i => if Nat.testBit i d then htGet d t1 i else htGet d t0 i

theorem htGet_mod {α : Type} : ∀ (d : Nat) (t : HTree d α) (i j : Nat),
    (∀ b < d, Nat.testBit i b = Nat.testBit j b) → htGet d t i = htGet d t j
  | 0, _, _, _, _ => rfl
  | d + 1, (t0, t1), i, j, h => by
      simp only [htGet, h d (Nat.lt_succ_self d)]
      split_ifs <;> exact htGet_mod d _ i j (fun b hb => h b (by omega))

theorem htGet_htZero {α : Type} (z : α) : ∀ (d i : Nat), htGet d (htZero d z) i = z
  | 0, _ => rfl
  | d + 1, i => by simp only [htZero, htGet]; split_ifs <;> exact htGet_htZero z d i

theorem htGet_htAdd : ∀ (d : Nat) (a b : HTree d (Nat × Nat)) (i : Nat),
    htGet d (htAdd d a b) i = ((htGet d a i).1 + (htGet d b i).1, (htGet d a i).2 + (htGet d b i).2)
  | 0, _, _, _ => rfl
  | d + 1, (a0, a1), (b0, b1), i => by simp only [htAdd, htGet]; split_ifs <;> exact htGet_htAdd d _ _ i

theorem htGet_ht2Add (dL : Nat) : ∀ (dC : Nat) (a b : HTree dC (HTree dL (Nat × Nat))) (i : Nat),
    htGet dC (ht2Add dL dC a b) i = htAdd dL (htGet dC a i) (htGet dC b i)
  | 0, _, _, _ => rfl
  | dC + 1, (a0, a1), (b0, b1), i => by simp only [ht2Add, htGet]; split_ifs <;> exact htGet_ht2Add dL dC _ _ i

theorem htGet_htSosMSB : ∀ (d : Nat) (t : HTree d (Nat × Nat)) (q : Nat), q < 2 ^ d →
    (htGet d (htSosMSB d t) q).1 = (∑ r ∈ Finset.range (2 ^ d), if (r &&& q) == r then (htGet d t r).1 else 0) ∧
    (htGet d (htSosMSB d t) q).2 = (∑ r ∈ Finset.range (2 ^ d), if (r &&& q) == r then (htGet d t r).2 else 0)
  | 0, a, q, hq => by
      have hqz : q = 0 := by omega
      subst hqz; simp [htSosMSB, htGet]
  | d + 1, (t0, t1), q, hq => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      rw [show htGet (d + 1) (htSosMSB (d + 1) (t0, t1)) q =
            if q.testBit d then htGet d (htAdd d (htSosMSB d t0) (htSosMSB d t1)) q else htGet d (htSosMSB d t0) q from rfl,
          hpow, Finset.sum_range_add, Finset.sum_range_add]
      have hg0 : ∀ r < 2 ^ d, htGet (d + 1) (t0, t1) r = htGet d t0 r := fun r hr => by
        simp [htGet, Nat.testBit_lt_two_pow hr]
      have hg1 : ∀ r < 2 ^ d, htGet (d + 1) (t0, t1) (2 ^ d + r) = htGet d t1 r := fun r hr => by
        have heq : 2 ^ d + r = r ||| (1 <<< d) := by rw [or_shiftLeft_eq_add hr, Nat.one_mul, Nat.add_comm]
        simp only [htGet, heq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_true, Bool.or_true, ↓reduceIte]
        exact htGet_mod d t1 _ r (fun b hb => by simp [Nat.testBit_or, show ¬ d = b by omega])
      by_cases hqd : q < 2 ^ d
      · have htb : Nat.testBit q d = false := Nat.testBit_lt_two_pow hqd
        simp only [htb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ih1, ih2⟩ := htGet_htSosMSB d t0 q hqd
        have hzero : ∀ f : Nat → Nat, (∑ r ∈ Finset.range (2 ^ d), if ((2 ^ d + r) &&& q) == 2 ^ d + r then f r else 0) = 0 := fun f =>
          Finset.sum_eq_zero fun r hr => by
            have hf : (((2 ^ d + r) &&& q) == 2 ^ d + r) = false := by
              cases h : ((2 ^ d + r) &&& q) == 2 ^ d + r
              · rfl
              · exfalso; have htr : 2 ^ d + r = r ||| (1 <<< d) := by rw [or_shiftLeft_eq_add (Finset.mem_range.mp hr), Nat.one_mul, Nat.add_comm]
                have := (testBit_sub_iff _ _).mp h d (by rw [htr]; simp [Nat.testBit_or, Nat.shiftLeft_eq])
                rw [htb] at this; exact Bool.false_ne_true this
            simp [hf]
        rw [ih1, ih2, hzero, hzero, add_zero, add_zero]
        exact ⟨Finset.sum_congr rfl fun r hr => by rw [hg0 r (Finset.mem_range.mp hr)],
               Finset.sum_congr rfl fun r hr => by rw [hg0 r (Finset.mem_range.mp hr)]⟩
      · set q' := q - 2 ^ d
        have hq' : q' < 2 ^ d := by omega
        have hqq : q = q' ||| (1 <<< d) := by rw [or_shiftLeft_eq_add hq', Nat.one_mul]; omega
        have htb : Nat.testBit q d = true := by rw [hqq]; simp [Nat.testBit_or, Nat.shiftLeft_eq]
        simp only [htb, ↓reduceIte, htGet_htAdd]
        have hmod : ∀ b < d, Nat.testBit q b = Nat.testBit q' b := fun b hb => by
          rw [hqq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [show ¬ d = b by omega]
        rw [htGet_mod d _ q q' hmod, htGet_mod d _ q q' hmod]
        obtain ⟨i01, i02⟩ := htGet_htSosMSB d t0 q' hq'
        obtain ⟨i11, i12⟩ := htGet_htSosMSB d t1 q' hq'
        have hs0 : ∀ r < 2 ^ d, ((r &&& q') == r) = ((r &&& q) == r) := fun r hr => by
          apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
          constructor <;> intro ha b hb
          · have hbd : b < d := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega : 0 < 2) (show d ≤ b by omega))); simp [this] at hb
            rw [hmod b hbd]; exact ha b hb
          · have hbd : b < d := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega : 0 < 2) (show d ≤ b by omega))); simp [this] at hb
            rw [← hmod b hbd]; exact ha b hb
        have hs1 : ∀ r < 2 ^ d, ((r &&& q') == r) = (((2 ^ d + r) &&& q) == 2 ^ d + r) := fun r hr => by
          have htr : 2 ^ d + r = r ||| (1 <<< d) := by rw [or_shiftLeft_eq_add hr, Nat.one_mul, Nat.add_comm]
          rw [htr, hqq]; apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
          constructor <;> intro ha b hb
          · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hb ⊢
            rcases hb with h1 | rfl; exact Or.inl (ha b h1); exact Or.inr rfl
          · have hbd : b < d := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega : 0 < 2) (show d ≤ b by omega))); simp [this] at hb
            have := ha b (by simp [Nat.testBit_or, hb]); rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at this; simpa [show ¬ d = b by omega] using this
        rw [i01, i02, i11, i12]
        exact ⟨congrArg₂ (· + ·)
                 (Finset.sum_congr rfl fun r hr => by have hr' := Finset.mem_range.mp hr; rw [hg0 r hr', hs0 r hr'])
                 (Finset.sum_congr rfl fun r hr => by have hr' := Finset.mem_range.mp hr; rw [hg1 r hr', hs1 r hr']),
               congrArg₂ (· + ·)
                 (Finset.sum_congr rfl fun r hr => by have hr' := Finset.mem_range.mp hr; rw [hg0 r hr', hs0 r hr'])
                 (Finset.sum_congr rfl fun r hr => by have hr' := Finset.mem_range.mp hr; rw [hg1 r hr', hs1 r hr'])⟩

private theorem splitWMAt_spec (mid : Nat) : ∀ (xs : List (Nat × Nat × Nat)),
    (xs.map Prod.fst).Pairwise (· < ·) →
    (splitWMAt mid xs).1 ++ (splitWMAt mid xs).2 = xs ∧
    (∀ e ∈ (splitWMAt mid xs).1, e.1 < mid) ∧
    (∀ e ∈ (splitWMAt mid xs).2, mid ≤ e.1)
  | [], _ => ⟨rfl, fun _ h => by simp [splitWMAt] at h, fun _ h => by simp [splitWMAt] at h⟩
  | (k, p, n) :: r, hpw => by
      rw [pairwise_fst_cons] at hpw; simp only [splitWMAt]
      by_cases hk : k < mid
      · simp only [hk, ↓reduceIte]
        obtain ⟨ha, h1, h2⟩ := splitWMAt_spec mid r hpw.2
        refine ⟨by simp [ha], fun e he => by rcases List.mem_cons.mp he with rfl | h; exact hk; exact h1 e h, h2⟩
      · simp only [hk, ↓reduceIte, List.nil_append]
        refine ⟨by simp, fun _ h => by simp at h, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | h; omega; have := hpw.1 e h; omega

theorem buildHTree_spec : ∀ (d lo : Nat) (xs : List (Nat × Nat × Nat)),
    (xs.map Prod.fst).Pairwise (· < ·) → (∀ e ∈ xs, lo ≤ e.1 ∧ e.1 < lo + 2 ^ d) →
    ∀ q < 2 ^ d,
      (htGet d (buildHTree d lo xs) q).1 = wmRawP xs (lo + q) ∧
      (htGet d (buildHTree d lo xs) q).2 = wmRawN xs (lo + q)
  | 0, lo, xs, _, hbd, q, hq => by
      have hqz : q = 0 := by omega
      subst hqz; simp only [Nat.add_zero]
      cases xs with
      | nil => simp [buildHTree, htGet, wmRawP, wmRawN]
      | cons e r =>
          rcases e with ⟨ek, ep, en⟩
          have hfold : ∀ (ys : List (Nat × Nat × Nat)) (acc : Nat × Nat),
              (ys.foldl (fun a x => (a.1 + x.2.1, a.2 + x.2.2)) acc).1 = acc.1 + (ys.map fun x => x.2.1).sum ∧
              (ys.foldl (fun a x => (a.1 + x.2.1, a.2 + x.2.2)) acc).2 = acc.2 + (ys.map fun x => x.2.2).sum := by
            intro ys; induction ys with
            | nil => intro acc; simp
            | cons x t ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; have := ih (acc.1 + x.2.1, acc.2 + x.2.2); omega
          have he : ek = lo := by have := hbd (ek, ep, en) (List.mem_cons_self ..); simp at this; omega
          have hr : ∀ x ∈ r, x.1 = lo := fun x hx => by have := hbd x (List.mem_cons_of_mem _ hx); simp at this; omega
          simp only [buildHTree, htGet, wmRawP, wmRawN, List.map_cons, List.sum_cons, he, beq_self_eq_true, ↓reduceIte]
          have hf := hfold r (ep, en)
          have hm1 : (r.map fun x => if x.1 == lo then x.2.1 else 0) = r.map fun x => x.2.1 := List.map_congr_left fun x hx => by simp [hr x hx]
          have hm2 : (r.map fun x => if x.1 == lo then x.2.2 else 0) = r.map fun x => x.2.2 := List.map_congr_left fun x hx => by simp [hr x hx]
          rw [hm1, hm2]; exact hf
  | d + 1, lo, xs, hpw, hbd, q, hq => by
      cases xs with
      | nil => simp [buildHTree, htGet_htZero, wmRawP, wmRawN]
      | cons e r =>
          simp only [buildHTree, htGet, Nat.shiftLeft_eq, Nat.one_mul]
          set ys := e :: r
          obtain ⟨hap, h1, h2⟩ := splitWMAt_spec (lo + 2 ^ d) ys hpw
          set s1 := (splitWMAt (lo + 2 ^ d) ys).1; set s2 := (splitWMAt (lo + 2 ^ d) ys).2
          have hpw' : (s1.map Prod.fst).Pairwise (· < ·) ∧ (s2.map Prod.fst).Pairwise (· < ·) := by
            rw [← hap, List.map_append, List.pairwise_append] at hpw; exact ⟨hpw.1, hpw.2.1⟩
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
          have hraw : ∀ k, wmRawP ys k = wmRawP s1 k + wmRawP s2 k ∧ wmRawN ys k = wmRawN s1 k + wmRawN s2 k := fun k => by
            rw [← hap]; exact ⟨wmRawP_append s1 s2 k, wmRawN_append s1 s2 k⟩
          by_cases hqd : q < 2 ^ d
          · rw [Nat.testBit_lt_two_pow hqd]; simp only [Bool.false_eq_true, ↓reduceIte]
            have ih := buildHTree_spec d lo s1 hpw'.1 (fun x hx => ⟨(hbd x (hap ▸ List.mem_append_left _ hx)).1, h1 x hx⟩) q hqd
            have hz1 : wmRawP s2 (lo + q) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h2 x hx; simp [show ¬ x.1 = lo + q by omega]
            have hz2 : wmRawN s2 (lo + q) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h2 x hx; simp [show ¬ x.1 = lo + q by omega]
            rw [ih.1, ih.2, (hraw _).1, (hraw _).2, hz1, hz2, add_zero, add_zero]; exact ⟨rfl, rfl⟩
          · set q' := q - 2 ^ d
            have hq' : q' < 2 ^ d := by omega
            have hqq : q = q' ||| (1 <<< d) := by rw [or_shiftLeft_eq_add hq', Nat.one_mul]; omega
            have htb : Nat.testBit q d = true := by rw [hqq]; simp [Nat.testBit_or, Nat.shiftLeft_eq]
            simp only [htb, ↓reduceIte]
            rw [htGet_mod d _ q q' (fun b hb => by rw [hqq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [show ¬ d = b by omega])]
            have ih := buildHTree_spec d (lo + 2 ^ d) s2 hpw'.2 (fun x hx => ⟨h2 x hx, by have := (hbd x (hap ▸ List.mem_append_right _ hx)).2; omega⟩) q' hq'
            have hz1 : wmRawP s1 (lo + q) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h1 x hx; simp [show ¬ x.1 = lo + q by omega]
            have hz2 : wmRawN s1 (lo + q) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h1 x hx; simp [show ¬ x.1 = lo + q by omega]
            rw [show lo + 2 ^ d + q' = lo + q by omega] at ih
            rw [ih.1, ih.2, (hraw _).1, (hraw _).2, hz1, hz2, zero_add, zero_add]; exact ⟨rfl, rfl⟩

theorem buildHTree2_spec (dL : Nat) : ∀ (dC lo : Nat) (xs : List (Nat × Nat × Nat)),
    (xs.map Prod.fst).Pairwise (· < ·) → (∀ e ∈ xs, lo ≤ e.1 ∧ e.1 < lo + 2 ^ (dC + dL)) →
    ∀ qC < 2 ^ dC, ∀ qL < 2 ^ dL,
      (htGet dL (htGet dC (buildHTree2 dC dL lo xs) qC) qL).1 = wmRawP xs (lo + qC * 2 ^ dL + qL) ∧
      (htGet dL (htGet dC (buildHTree2 dC dL lo xs) qC) qL).2 = wmRawN xs (lo + qC * 2 ^ dL + qL)
  | 0, lo, xs, hpw, hbd, qC, hqC, qL, hqL => by
      have hqz : qC = 0 := by omega
      subst hqz
      simpa [buildHTree2, htGet] using buildHTree_spec dL lo xs hpw (by simpa using hbd) qL hqL
  | dC + 1, lo, xs, hpw, hbd, qC, hqC, qL, hqL => by
      cases xs with
      | nil => simp [buildHTree2, htGet_htZero, wmRawP, wmRawN]
      | cons e r =>
          simp only [buildHTree2, htGet, Nat.shiftLeft_eq, Nat.one_mul]
          set ys := e :: r
          obtain ⟨hap, h1, h2⟩ := splitWMAt_spec (lo + 2 ^ (dC + dL)) ys hpw
          set s1 := (splitWMAt (lo + 2 ^ (dC + dL)) ys).1; set s2 := (splitWMAt (lo + 2 ^ (dC + dL)) ys).2
          have hpw' : (s1.map Prod.fst).Pairwise (· < ·) ∧ (s2.map Prod.fst).Pairwise (· < ·) := by
            rw [← hap, List.map_append, List.pairwise_append] at hpw; exact ⟨hpw.1, hpw.2.1⟩
          have hpow : 2 ^ (dC + 1 + dL) = 2 ^ (dC + dL) + 2 ^ (dC + dL) := by rw [show dC + 1 + dL = (dC + dL) + 1 by omega, Nat.pow_succ]; omega
          have hraw : ∀ k, wmRawP ys k = wmRawP s1 k + wmRawP s2 k ∧ wmRawN ys k = wmRawN s1 k + wmRawN s2 k := fun k => by
            rw [← hap]; exact ⟨wmRawP_append s1 s2 k, wmRawN_append s1 s2 k⟩
          by_cases hqd : qC < 2 ^ dC
          · rw [Nat.testBit_lt_two_pow hqd]; simp only [Bool.false_eq_true, ↓reduceIte]
            have ih := buildHTree2_spec dL dC lo s1 hpw'.1 (fun x hx => ⟨(hbd x (hap ▸ List.mem_append_left _ hx)).1, h1 x hx⟩) qC hqd qL hqL
            have hlt : lo + qC * 2 ^ dL + qL < lo + 2 ^ (dC + dL) := by
              rw [Nat.pow_add]; have := Nat.mul_le_mul_right (2 ^ dL) hqd; rw [Nat.succ_mul] at this; omega
            have hz1 : wmRawP s2 (lo + qC * 2 ^ dL + qL) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h2 x hx; simp [show ¬ x.1 = lo + qC * 2 ^ dL + qL by omega]
            have hz2 : wmRawN s2 (lo + qC * 2 ^ dL + qL) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h2 x hx; simp [show ¬ x.1 = lo + qC * 2 ^ dL + qL by omega]
            rw [ih.1, ih.2, (hraw _).1, (hraw _).2, hz1, hz2, add_zero, add_zero]; exact ⟨rfl, rfl⟩
          · set q' := qC - 2 ^ dC
            have hq' : q' < 2 ^ dC := by rw [Nat.pow_succ] at hqC; omega
            have hqq : qC = q' ||| (1 <<< dC) := by rw [or_shiftLeft_eq_add hq', Nat.one_mul]; omega
            have htb : Nat.testBit qC dC = true := by rw [hqq]; simp [Nat.testBit_or, Nat.shiftLeft_eq]
            simp only [htb, ↓reduceIte]
            rw [htGet_mod dC _ qC q' (fun b hb => by rw [hqq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [show ¬ dC = b by omega])]
            have ih := buildHTree2_spec dL dC (lo + 2 ^ (dC + dL)) s2 hpw'.2 (fun x hx => ⟨h2 x hx, by have := (hbd x (hap ▸ List.mem_append_right _ hx)).2; omega⟩) q' hq' qL hqL
            have heq_idx : lo + 2 ^ (dC + dL) + q' * 2 ^ dL + qL = lo + qC * 2 ^ dL + qL := by
              have hqCe : qC = 2 ^ dC + q' := by omega
              rw [Nat.pow_add, hqCe, Nat.add_mul]; omega
            have hge : lo + 2 ^ (dC + dL) ≤ lo + qC * 2 ^ dL + qL := by omega
            have hz1 : wmRawP s1 (lo + qC * 2 ^ dL + qL) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h1 x hx; simp [show ¬ x.1 = lo + qC * 2 ^ dL + qL by omega]
            have hz2 : wmRawN s1 (lo + qC * 2 ^ dL + qL) = 0 := List.sum_eq_zero fun v hv => by
              rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩; have := h1 x hx; simp [show ¬ x.1 = lo + qC * 2 ^ dL + qL by omega]
            rw [heq_idx] at ih
            rw [ih.1, ih.2, (hraw _).1, (hraw _).2, hz1, hz2, zero_add, zero_add]; exact ⟨rfl, rfl⟩

theorem checkCSos2_spec (dL : Nat) (cTris : List Nat) (chkLeaf : Nat → HTree dL (Nat × Nat) → Bool) :
    ∀ (dC curMc : Nat) (t : HTree dC (HTree dL (Nat × Nat))),
      checkCSos2 dL cTris chkLeaf dC curMc t = true →
      ∀ rC < 2 ^ dC, noTri cTris ((curMc <<< dC) + rC) = true →
        ∃ sub : HTree dL (Nat × Nat), chkLeaf ((curMc <<< dC) + rC) sub = true ∧
          ∀ qL < 2 ^ dL,
            (htGet dL sub qL).1 = (∑ uC ∈ Finset.range (2 ^ dC), if (uC &&& rC) == uC then
              ∑ uL ∈ Finset.range (2 ^ dL), if (uL &&& qL) == uL then (htGet dL (htGet dC t uC) uL).1 else 0 else 0) ∧
            (htGet dL sub qL).2 = (∑ uC ∈ Finset.range (2 ^ dC), if (uC &&& rC) == uC then
              ∑ uL ∈ Finset.range (2 ^ dL), if (uL &&& qL) == uL then (htGet dL (htGet dC t uC) uL).2 else 0 else 0)
  | 0, curMc, t, hok, rC, hrC, hnt => by
      have hrz : rC = 0 := by omega
      subst hrz
      simp only [Nat.shiftLeft_zero, Nat.add_zero] at hnt ⊢
      simp only [checkCSos2, hnt, ↓reduceIte] at hok
      refine ⟨htSosMSB dL t, hok, fun qL hqL => ?_⟩
      simpa [htGet] using htGet_htSosMSB dL t qL hqL
  | dC + 1, curMc, (t0, t1), hok, rC, hrC, hnt => by
      simp only [checkCSos2] at hok
      cases h0 : checkCSos2 dL cTris chkLeaf dC (curMc * 2) t0
      · simp [h0] at hok
      · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have hpow : 2 ^ (dC + 1) = 2 ^ dC + 2 ^ dC := by rw [Nat.pow_succ]; omega
        have hg0 : ∀ u < 2 ^ dC, htGet (dC + 1) (t0, t1) u = htGet dC t0 u := fun u hu => by simp [htGet, Nat.testBit_lt_two_pow hu]
        have hg1 : ∀ u < 2 ^ dC, htGet (dC + 1) (t0, t1) (2 ^ dC + u) = htGet dC t1 u := fun u hu => by
          have heq : 2 ^ dC + u = u ||| (1 <<< dC) := by rw [or_shiftLeft_eq_add hu, Nat.one_mul, Nat.add_comm]
          simp only [htGet, heq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_true, Bool.or_true, ↓reduceIte]
          exact htGet_mod dC t1 _ u (fun b hb => by simp [Nat.testBit_or, show ¬ dC = b by omega])
        by_cases hrd : rC < 2 ^ dC
        · have hidx : ((curMc * 2) <<< dC) + rC = (curMc <<< (dC + 1)) + rC := by
            simp only [Nat.shiftLeft_eq, Nat.pow_succ]; ring
          obtain ⟨sub, hchk, hsub⟩ := checkCSos2_spec dL cTris chkLeaf dC (curMc * 2) t0 h0 rC hrd (by rwa [hidx])
          refine ⟨sub, by rwa [← hidx], fun qL hqL => ?_⟩
          rw [hpow, Finset.sum_range_add, Finset.sum_range_add]
          have hz : ∀ f : Nat → Nat, (∑ u ∈ Finset.range (2 ^ dC), if ((2 ^ dC + u) &&& rC) == 2 ^ dC + u then f u else 0) = 0 := fun f =>
            Finset.sum_eq_zero fun u hu => by
              have hf : (((2 ^ dC + u) &&& rC) == 2 ^ dC + u) = false := by
                cases h : ((2 ^ dC + u) &&& rC) == 2 ^ dC + u
                · rfl
                · exfalso; have htr : 2 ^ dC + u = u ||| (1 <<< dC) := by rw [or_shiftLeft_eq_add (Finset.mem_range.mp hu), Nat.one_mul, Nat.add_comm]
                  have := (testBit_sub_iff _ _).mp h dC (by rw [htr]; simp [Nat.testBit_or, Nat.shiftLeft_eq])
                  rw [Nat.testBit_lt_two_pow hrd] at this; exact Bool.false_ne_true this
              simp [hf]
          rw [(hsub qL hqL).1, (hsub qL hqL).2, hz, hz, add_zero, add_zero]
          exact ⟨Finset.sum_congr rfl fun u hu => by rw [hg0 u (Finset.mem_range.mp hu)],
                 Finset.sum_congr rfl fun u hu => by rw [hg0 u (Finset.mem_range.mp hu)]⟩
        · set r' := rC - 2 ^ dC
          have hr' : r' < 2 ^ dC := by omega
          have hidx : ((curMc * 2 + 1) <<< dC) + r' = (curMc <<< (dC + 1)) + rC := by
            simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ dC), Nat.add_assoc]
            congr 1; omega
          have hsub_mc1 : (((curMc * 2 + 1) <<< dC) &&& ((curMc * 2 + 1) <<< dC + r')) == ((curMc * 2 + 1) <<< dC) := by
            have hor : (curMc * 2 + 1) <<< dC + r' = r' ||| ((curMc * 2 + 1) <<< dC) := by
              rw [or_shiftLeft_eq_add hr', Nat.add_comm, Nat.shiftLeft_eq]
            rw [hor]; exact (testBit_sub_iff _ _).mpr (fun b hb => by simp [Nat.testBit_or, hb])
          have hnt1 : noTri cTris ((curMc * 2 + 1) <<< dC) = true := noTri_mono hsub_mc1 (by rwa [hidx])
          simp only [hnt1, ↓reduceIte] at hok
          obtain ⟨sub, hchk, hsub⟩ := checkCSos2_spec dL cTris chkLeaf dC (curMc * 2 + 1) (ht2Add dL dC t0 t1) hok r' hr' (by rwa [hidx])
          refine ⟨sub, by rwa [← hidx], fun qL hqL => ?_⟩
          have hrr : rC = r' ||| (1 <<< dC) := by rw [or_shiftLeft_eq_add hr', Nat.one_mul]; omega
          have hs0 : ∀ u < 2 ^ dC, ((u &&& r') == u) = ((u &&& rC) == u) := fun u hu => by
            rw [hrr]; apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
            constructor <;> intro ha b hb
            · simp [Nat.testBit_or, ha b hb]
            · have hbd : b < dC := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega : 0 < 2) (show dC ≤ b by omega))); simp [this] at hb
              have := ha b hb; rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at this; simpa [show ¬ dC = b by omega] using this
          have hs1 : ∀ u < 2 ^ dC, ((u &&& r') == u) = (((2 ^ dC + u) &&& rC) == 2 ^ dC + u) := fun u hu => by
            have htr : 2 ^ dC + u = u ||| (1 <<< dC) := by rw [or_shiftLeft_eq_add hu, Nat.one_mul, Nat.add_comm]
            rw [htr, hrr]; apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
            constructor <;> intro ha b hb
            · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hb ⊢
              rcases hb with h1 | rfl; exact Or.inl (ha b h1); exact Or.inr rfl
            · have hbd : b < dC := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega : 0 < 2) (show dC ≤ b by omega))); simp [this] at hb
              have := ha b (by simp [Nat.testBit_or, hb]); rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at this; simpa [show ¬ dC = b by omega] using this
          have h1 := (hsub qL hqL).1; have h2 := (hsub qL hqL).2
          simp_rw [htGet_ht2Add, htGet_htAdd] at h1 h2
          rw [hpow, Finset.sum_range_add, Finset.sum_range_add, h1, h2]
          constructor
          · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u hu => ?_
            have hu' := Finset.mem_range.mp hu; rw [hg0 u hu', hg1 u hu', ← hs0 u hu', ← hs1 u hu']
            split_ifs
            · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
            · simp
          · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u hu => ?_
            have hu' := Finset.mem_range.mp hu; rw [hg0 u hu', hg1 u hu', ← hs0 u hu', ← hs1 u hu']
            split_ifs
            · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
            · simp

/-! ## 4. `checkLeafTree_spec` & `checkSwarShard12_sound` -/

private theorem forbWordFromPre_false (pre : List (Nat × Nat)) (mlHi mlLo : Nat)
    (hmlLo : mlLo < 2 ^ 12) (hfree : ∀ p ∈ pre, (p.1 &&& mlHi) == p.1 → Nat.testBit p.2 (64 * mlLo + 63) = false) :
    Nat.testBit (forbWordFromPre pre mlHi) (64 * mlLo + 63) = false := by
  have haux : ∀ (ps : List (Nat × Nat)) (acc : Nat),
      Nat.testBit acc (64 * mlLo + 63) = false →
      (∀ p ∈ ps, (p.1 &&& mlHi) == p.1 → Nat.testBit p.2 (64 * mlLo + 63) = false) →
      Nat.testBit (ps.foldl (fun a p => if (p.1 &&& mlHi) == p.1 then if p.2 == hMask12 then hMask12 else a ||| p.2 else a) acc) (64 * mlLo + 63) = false := by
    intro ps; induction ps with
    | nil => intro acc ha _; exact ha
    | cons p r ih =>
        intro acc ha hf; simp only [List.foldl_cons]
        apply ih _ _ (fun q hq => hf q (List.mem_cons_of_mem _ hq))
        split_ifs with h1 h2
        · have hne : p.2 ≠ hMask12 := by
            intro hc; have := congrArg (fun z => Nat.testBit z (64 * mlLo + 63)) hc
            rw [hf p (List.mem_cons_self ..) h1, hMask12, ← testBit_laneGet_eq _ mlLo 63 (by omega), (repLane2_spec 12 (by decide)).2 mlLo hmlLo] at this
            exact Bool.false_ne_true (this.trans (by decide))
          exact absurd (beq_iff_eq.mp h2) hne
        · rw [Nat.testBit_or, ha, hf p (List.mem_cons_self ..) h1]; rfl
        · exact ha
  exact haux pre 0 (Nat.zero_testBit _) hfree

private theorem checkLeafTree_spec (pre : List (Nat × Nat)) (cap12 : Nat)
    (hcap_lt : cap12 < 2 ^ (64 * 2 ^ 12)) (hcap_62 : ∀ i < 2 ^ 12, laneGet cap12 i < 2 ^ 62) :
    ∀ (dL curHi : Nat) (t : HTree dL (Nat × Nat)),
      checkLeafTree pre cap12 dL curHi t = true →
      ∀ rL < 2 ^ dL, ∀ mlLo < 2 ^ 12,
        (∀ p ∈ pre, (p.1 &&& ((curHi <<< dL) + rL)) == p.1 → Nat.testBit p.2 (64 * mlLo + 63) = false) →
        evalMonoW (htGet dL t rL).1 (htGet dL t rL).2 mlLo ≤ (laneGet cap12 mlLo : Int) - (capBiasVal : Int)
  | 0, curHi, (pos, neg), hok, rL, hrL, mlLo, hmlLo, hfree => by
      have hrz : rL = 0 := by omega
      subst hrz
      simp only [Nat.shiftLeft_zero, Nat.add_zero] at hfree
      simp only [checkLeafTree, htGet] at hok ⊢
      have hf0 := forbWordFromPre_false pre curHi mlLo hmlLo hfree
      have hne : (forbWordFromPre pre curHi == hMask12) = false := by
        apply beq_false_of_ne; intro hc
        have := congrArg (fun z => Nat.testBit z (64 * mlLo + 63)) hc
        rw [hf0, hMask12, ← testBit_laneGet_eq _ mlLo 63 (by omega), (repLane2_spec 12 (by decide)).2 mlLo hmlLo] at this
        exact Bool.false_ne_true (this.trans (by decide))
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      have hp_sp := allLanesLtMask12_sound (bits := 48) (by omega) hok.1.1
      have hn_sp := allLanesLtMask12_sound (bits := 48) (by omega) hok.1.2
      have hsp_bd : ∀ i < 2 ^ 12, (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet pos t else 0) < 2 ^ 60 := fun i _ => by
        calc (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet pos t else 0)
            ≤ ∑ _t ∈ Finset.range (2 ^ 12), (2 ^ 48 - 1) := Finset.sum_le_sum fun t ht => by split_ifs; have := hp_sp.2 t (Finset.mem_range.mp ht); omega; omega
          _ < 2 ^ 60 := by simp
      have hsn_bd : ∀ i < 2 ^ 12, (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet neg t else 0) < 2 ^ 60 := fun i _ => by
        calc (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet neg t else 0)
            ≤ ∑ _t ∈ Finset.range (2 ^ 12), (2 ^ 48 - 1) := Finset.sum_le_sum fun t ht => by split_ifs; have := hn_sp.2 t (Finset.mem_range.mp ht); omega; omega
          _ < 2 ^ 60 := by simp
      have hpS := sos12W_spec hp_sp.1 hsp_bd
      have hnS := sos12W_spec hn_sp.1 hsn_bd
      have hcb : cbVec12 < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet cbVec12 i = capBiasVal :=
        repLane2_spec (v := capBiasVal) 12 (by decide)
      have hhm : hMask12 < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet hMask12 i = laneHalf :=
        repLane2_spec (v := laneHalf) 12 (by decide)
      have hw := laneGet_add_no_carry (2 ^ 12) (sos12W pos) cbVec12 hpS.1 hcb.1 (fun i hi => by
        rw [hcb.2 i hi]; have := hpS.2 i hi; have := hsp_bd i hi; unfold capBiasVal; omega)
      have hlv1 := laneGet_add_no_carry (2 ^ 12) hMask12 (sos12W neg) hhm.1 hnS.1 (fun i hi => by
        rw [hhm.2 i hi]; have := hnS.2 i hi; have := hsn_bd i hi; unfold laneHalf; omega)
      have hlv := laneGet_add_no_carry (2 ^ 12) (hMask12 + sos12W neg) cap12 hlv1.1 hcap_lt (fun i hi => by
        rw [hlv1.2 i hi, hhm.2 i hi]; have := hnS.2 i hi; have := hsn_bd i hi; have := hcap_62 i hi; unfold laneHalf; omega)
      have hchk := swarCheckVecFast_sound (limFn := fun i => laneGet (sos12W neg) i + laneGet cap12 i) 12 hw.1
        (fun i hi => by rw [hw.2 i hi, hcb.2 i hi]; have := hpS.2 i hi; have := hsp_bd i hi; unfold capBiasVal laneHalf; omega)
        hlv.1 (fun i hi => ⟨by rw [hlv.2 i hi, hlv1.2 i hi, hhm.2 i hi]; omega, by have := hnS.2 i hi; have := hsn_bd i hi; have := hcap_62 i hi; unfold laneHalf; omega⟩)
        hok.2 mlLo hmlLo
      rcases hchk with h1 | h2
      · rw [hf0] at h1; exact absurd h1 Bool.false_ne_true
      · rw [hw.2 mlLo hmlLo, hcb.2 mlLo hmlLo] at h2
        rw [evalMonoW_eq_sos12 hmlLo hp_sp hn_sp]
        clear hcap_lt hp_sp hn_sp hpS hnS hcb hhm hw hlv1 hlv hsp_bd hsn_bd hcap_62
        omega
  | dL + 1, curHi, (t0, t1), hok, rL, hrL, mlLo, hmlLo, hfree => by
      simp only [checkLeafTree, Bool.and_eq_true] at hok
      by_cases hrd : rL < 2 ^ dL
      · have hidx : ((curHi * 2) <<< dL) + rL = (curHi <<< (dL + 1)) + rL := by
          simp only [Nat.shiftLeft_eq, Nat.pow_succ]; ring
        have := checkLeafTree_spec pre cap12 hcap_lt hcap_62 dL (curHi * 2) t0 hok.1 rL hrd mlLo hmlLo (by rwa [hidx])
        simpa [htGet, Nat.testBit_lt_two_pow hrd] using this
      · set r' := rL - 2 ^ dL
        have hr' : r' < 2 ^ dL := by rw [Nat.pow_succ] at hrL; omega
        have hidx : ((curHi * 2 + 1) <<< dL) + r' = (curHi <<< (dL + 1)) + rL := by
          simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ dL), Nat.add_assoc]
          congr 1; omega
        have hrr : rL = r' ||| (1 <<< dL) := by rw [or_shiftLeft_eq_add hr', Nat.one_mul]; omega
        have htb : Nat.testBit rL dL = true := by rw [hrr]; simp [Nat.testBit_or, Nat.shiftLeft_eq]
        have := checkLeafTree_spec pre cap12 hcap_lt hcap_62 dL (curHi * 2 + 1) t1 hok.2 r' hr' mlLo hmlLo (by rwa [hidx])
        simp only [htGet, htb, ↓reduceIte]
        rwa [htGet_mod dL t1 rL r' (fun b hb => by rw [hrr, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [show ¬ dL = b by omega])]

theorem bh12List_eq : bh12List = (List.range 12).map fun b => bitHighPow2 12 b hMask12 := by
  simp [bh12List, List.range_succ]

theorem checkSwarShard12_sound (dC dL pfx kB : Nat) (hkB : kB ≤ 12)
    (cTris : List Nat) (c2l1 c1l2 : List (Nat × Nat)) (l3 : List Nat)
    (mCL : List (Nat × List (Nat × Nat))) (capFn : Nat → Nat × Nat)
    (hpw : (mCL.map Prod.fst).Pairwise (· < ·)) (hlen : mCL.length ≤ 16384)
    (hok : checkSwarShard12 dC dL pfx kB cTris c2l1 c1l2 l3 mCL capFn = true)
    (mc ml : Nat) (hpfx : mc >>> dC = pfx) (hml : ml < 2 ^ (12 + dL))
    (hnc : noTri cTris mc = true)
    (hc2 : ∀ p ∈ c2l1, (p.1 &&& mc) == p.1 → (p.2 &&& ml) != p.2)
    (hc1 : ∀ p ∈ c1l2, (p.1 &&& mc) == p.1 → (p.2 &&& ml) != p.2)
    (hl3 : ∀ lm ∈ l3, (lm &&& ml) != lm) :
    let cp := capFn mc
    cp.1 ≤ kB ∧
    evalWM (unpackWMSparse mCL) ((mc <<< (12 + dL)) ||| ml) ≤
      (laneGet cp.2 (ml % 2 ^ cp.1) : Int) - (capBiasVal : Int) := by
  unfold checkSwarShard12 at hok
  obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
  set unp := unpackWMSparse mCL
  have hunp_fst : unp.map Prod.fst = mCL.map Prod.fst := by
    have haux : ∀ xs, (unpackWMSparse xs).map Prod.fst = xs.map Prod.fst := fun xs => by
      induction xs with | nil => rfl | cons e r ih => rcases e with ⟨_, _⟩; simp [unpackWMSparse, ih]
    exact haux mCL
  have hunp_len : unp.length = mCL.length := by
    have := congrArg List.length hunp_fst; simpa using this
  have hunp_ok := wmOk_of_topMask (bits := 44) (by omega) hok1
  obtain ⟨hfp_pw, hfp_lt, hfp_raw⟩ := filterMergePfx_props (dC + dL) pfx unp (hunp_fst ▸ hpw) (hunp_len ▸ hlen)
  set filt := filterMergePfx (dC + dL) pfx unp
  set rC := mc % 2 ^ dC
  have hrC : rC < 2 ^ dC := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmc_eq : (pfx <<< dC) + rC = mc := by
    rw [Nat.shiftLeft_eq, ← hpfx, Nat.shiftRight_eq_div_pow, Nat.mul_comm]; exact Nat.div_add_mod mc (2 ^ dC)
  obtain ⟨sub, hchk, hsub⟩ := checkCSos2_spec dL cTris _ dC pfx (buildHTree2 dC dL 0 filt) hok2 rC hrC (by rwa [hmc_eq])
  rw [hmc_eq] at hchk
  dsimp only at hchk
  set cp := capFn mc
  by_cases hcp : cp.1 ≤ kB ∧ allLanesLt62N (64 <<< cp.1) (ttbMaskOf cp.1) cp.2 = true
  · have hcpt : (!(decide (cp.1 ≤ kB) && allLanesLt62N (64 <<< cp.1) (ttbMaskOf cp.1) cp.2)) = false := by simp [hcp.1, hcp.2]
    simp only [hcpt, Bool.false_eq_true, ↓reduceIte] at hchk
    have hcp_sp := allLanesLt62N_sound cp.1 (by simpa [Nat.shiftLeft_eq, ttbMaskOf] using hcp.2)
    have hd := dupPow2_spec (12 - cp.1) (2 ^ cp.1) cp.2 (Nat.two_pow_pos _) hcp_sp.1
    have hpow12 : 2 ^ cp.1 * 2 ^ (12 - cp.1) = 2 ^ 12 := by rw [← Nat.pow_add]; congr 1; omega
    set cap12 := dupPow2 (64 <<< cp.1) (12 - cp.1) cp.2
    have hcap_lt : cap12 < 2 ^ (64 * 2 ^ 12) := by dsimp only [cap12]; rw [Nat.shiftLeft_eq, ← hpow12]; exact hd.1
    have hcap_62 : ∀ i < 2 ^ 12, laneGet cap12 i < 2 ^ 62 := fun i hi => by
      dsimp only [cap12]; rw [Nat.shiftLeft_eq, hd.2 i (by rwa [hpow12])]; exact hcp_sp.2 _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    set mlHi := ml >>> 12; set mlLo := ml &&& 4095
    have hmlHi : mlHi < 2 ^ dL := by dsimp only [mlHi]; rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; rwa [Nat.add_comm]
    have hmlLo : mlLo < 2 ^ 12 := by dsimp only [mlLo]; rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hpat_ok : ∀ lm : Nat, ((lm >>> 12) &&& mlHi) == (lm >>> 12) →
        Nat.testBit (patHighW bh12List hMask12 (lm &&& 4095)) (64 * mlLo + 63) = ((lm &&& ml) == lm) := fun lm hhi => by
      rw [bh12List_eq]
      have hps := patHighW_sound ((List.range 12).map fun b => bitHighPow2 12 b hMask12)
        (pat := lm &&& 4095) (i := mlLo)
        (fun j hj => by simp at hj; simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; exact testBit_bitHighPow2 hj hmlLo)
        (by simp; rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide))
        (by simpa using hmlLo)
      simp only [List.length_map, List.length_range] at hps
      change Nat.testBit (patHighW ((List.range 12).map fun b => bitHighPow2 12 b hMask12) hMask12 (lm &&& 4095)) (64 * mlLo + 63) = _ at hps
      rw [hps]
      apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
      constructor
      · intro hlo b hb
        by_cases hb12 : b < 12
        · have ht4 : ∀ x < 12, Nat.testBit 4095 x = true := by decide
          have h1 := hlo b (by rw [Nat.testBit_and, hb, ht4 b hb12]; rfl)
          dsimp only [mlLo] at h1; rw [Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.1
        · have := (testBit_sub_iff _ _).mp hhi (b - 12) (by rw [Nat.testBit_shiftRight, show 12 + (b - 12) = b by omega]; exact hb)
          dsimp only [mlHi] at this; rwa [Nat.testBit_shiftRight, show 12 + (b - 12) = b by omega] at this
      · intro hall b hb
        rw [Nat.testBit_and, Bool.and_eq_true] at hb
        dsimp only [mlLo]; rw [Nat.testBit_and, hall b hb.1, hb.2]; rfl
    have hpre_free : ∀ p ∈ preForbPats12 c2l1 c1l2 (l3.map fun lm => (lm >>> 12, patHighW bh12List hMask12 (lm &&& 4095))) mc,
        (p.1 &&& mlHi) == p.1 → Nat.testBit p.2 (64 * mlLo + 63) = false := by
      have hfold_ok : ∀ (ls : List (Nat × Nat)) (acc : List (Nat × Nat)),
          (∀ q ∈ ls, (q.1 &&& mc) == q.1 → (q.2 &&& ml) != q.2) →
          (∀ p ∈ acc, (p.1 &&& mlHi) == p.1 → Nat.testBit p.2 (64 * mlLo + 63) = false) →
          ∀ p ∈ ls.foldl (fun a q => if (q.1 &&& mc) == q.1 then (q.2 >>> 12, patHighW bh12List hMask12 (q.2 &&& 4095)) :: a else a) acc,
            (p.1 &&& mlHi) == p.1 → Nat.testBit p.2 (64 * mlLo + 63) = false := by
        intro ls; induction ls with
        | nil => intro acc _ ha; exact ha
        | cons q r ih =>
            intro acc hq ha; simp only [List.foldl_cons]
            apply ih _ (fun u hu => hq u (List.mem_cons_of_mem _ hu))
            intro p hp hhi; split_ifs at hp with hqc
            · rcases List.mem_cons.mp hp with rfl | hp'
              · rw [hpat_ok q.2 hhi]; have := hq q (List.mem_cons_self ..) hqc
                clear * - this; cases h : (q.2 &&& ml) == q.2 <;> simp_all
              · exact ha p hp' hhi
            · exact ha p hp hhi
      exact hfold_ok c1l2 _ hc1 (hfold_ok c2l1 _ hc2 fun p hp hhi => by
        rcases List.mem_map.mp hp with ⟨lm, hlm, rfl⟩
        rw [hpat_ok lm hhi]; have := hl3 lm hlm; clear * - this; cases h : (lm &&& ml) == lm <;> simp_all)
    have hleaf := checkLeafTree_spec _ cap12 hcap_lt hcap_62 dL 0 sub hchk mlHi hmlHi mlLo hmlLo (by simpa using hpre_free)
    set pos := (htGet dL sub mlHi).1; set neg := (htGet dL sub mlHi).2
    have hsub_hi := hsub mlHi hmlHi
    have hht := buildHTree2_spec dL dC 0 filt hfp_pw (fun e he => ⟨Nat.zero_le _, by simpa using hfp_lt e he⟩)
    set targetHi := (mc <<< dL) ||| mlHi
    have hpos_eq : pos = (unp.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.1 else 0).sum ∧
                   neg = (unp.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.2 else 0).sum := by
      -- Combine `hsub_hi`, `hht`, `hfp_raw`
      have h1 := hsub_hi.1; have h2 := hsub_hi.2
      have hterm : ∀ (f : (Nat × Nat × Nat) → Nat) (g : Nat × Nat → Nat),
          (∀ uC < 2 ^ dC, ∀ uL < 2 ^ dL, g (htGet dL (htGet dC (buildHTree2 dC dL 0 filt) uC) uL) =
            (unp.map fun e => if ((e.1 >>> (dC + dL)) &&& pfx) == (e.1 >>> (dC + dL)) && (e.1 &&& ((1 <<< (dC + dL)) - 1)) == uC * 2 ^ dL + uL then f e else 0).sum) →
          (∑ uC ∈ Finset.range (2 ^ dC), if (uC &&& rC) == uC then
            ∑ uL ∈ Finset.range (2 ^ dL), if (uL &&& mlHi) == uL then g (htGet dL (htGet dC (buildHTree2 dC dL 0 filt) uC) uL) else 0 else 0) =
          (unp.map fun e => if (e.1 &&& targetHi) == e.1 then f e else 0).sum := by
        intro f g hfg
        have hrew : (∑ uC ∈ Finset.range (2 ^ dC), if (uC &&& rC) == uC then
              ∑ uL ∈ Finset.range (2 ^ dL), if (uL &&& mlHi) == uL then g (htGet dL (htGet dC (buildHTree2 dC dL 0 filt) uC) uL) else 0 else 0) =
            ∑ uC ∈ Finset.range (2 ^ dC), ∑ uL ∈ Finset.range (2 ^ dL),
              (unp.map fun e => if (uC &&& rC) == uC && (uL &&& mlHi) == uL && ((e.1 >>> (dC + dL)) &&& pfx) == (e.1 >>> (dC + dL)) && (e.1 &&& ((1 <<< (dC + dL)) - 1)) == uC * 2 ^ dL + uL then f e else 0).sum := by
          refine Finset.sum_congr rfl fun uC huC => ?_
          by_cases hc : (uC &&& rC) == uC
          · simp only [hc, ↓reduceIte, Bool.true_and]
            refine Finset.sum_congr rfl fun uL huL => ?_
            by_cases hl : (uL &&& mlHi) == uL
            · simp only [hl, ↓reduceIte, Bool.true_and]; exact hfg uC (Finset.mem_range.mp huC) uL (Finset.mem_range.mp huL)
            · simp [hl]
          · simp [hc]
        rw [hrew]
        have hswap : ∀ (ls : List (Nat × Nat × Nat)),
            (∑ uC ∈ Finset.range (2 ^ dC), ∑ uL ∈ Finset.range (2 ^ dL),
              (ls.map fun e => if (uC &&& rC) == uC && (uL &&& mlHi) == uL && ((e.1 >>> (dC + dL)) &&& pfx) == (e.1 >>> (dC + dL)) && (e.1 &&& ((1 <<< (dC + dL)) - 1)) == uC * 2 ^ dL + uL then f e else 0).sum) =
            (ls.map fun e => ∑ uC ∈ Finset.range (2 ^ dC), ∑ uL ∈ Finset.range (2 ^ dL),
              if (uC &&& rC) == uC && (uL &&& mlHi) == uL && ((e.1 >>> (dC + dL)) &&& pfx) == (e.1 >>> (dC + dL)) && (e.1 &&& ((1 <<< (dC + dL)) - 1)) == uC * 2 ^ dL + uL then f e else 0).sum := by
          intro ls; induction ls with
          | nil => simp
          | cons e r ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        rw [hswap]; congr 1; refine List.map_congr_left fun e _ => ?_
        set q := e.1 &&& ((1 <<< (dC + dL)) - 1)
        have hq : q < 2 ^ (dC + dL) := by dsimp only [q]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        set c0 := q / 2 ^ dL; set l0 := q % 2 ^ dL
        have hc0 : c0 < 2 ^ dC := by dsimp only [c0]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact hq
        have hl0 : l0 < 2 ^ dL := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hdm : q = c0 * 2 ^ dL + l0 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod q (2 ^ dL)).symm
        have huniq : ∀ uC uL, uL < 2 ^ dL → (q = uC * 2 ^ dL + uL ↔ uC = c0 ∧ uL = l0) := fun uC uL huL => by
          constructor
          · intro heq; have h1' : q / 2 ^ dL = uC := by rw [heq, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt huL, Nat.add_zero]
            have h2' : q % 2 ^ dL = uL := by rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt huL]
            exact ⟨h1'.symm, h2'.symm⟩
          · rintro ⟨rfl, rfl⟩; exact hdm
        rw [Finset.sum_eq_single c0 (fun uC _ hne => Finset.sum_eq_zero fun uL huL => by
              have : (q == uC * 2 ^ dL + uL) = false := beq_false_of_ne (fun h => hne ((huniq uC uL (Finset.mem_range.mp huL)).mp h).1)
              simp [q, this]) (fun h => absurd (Finset.mem_range.mpr hc0) h)]
        rw [Finset.sum_eq_single l0 (fun uL huL hne => by
              have : (q == c0 * 2 ^ dL + uL) = false := beq_false_of_ne (fun h => hne ((huniq c0 uL (Finset.mem_range.mp huL)).mp h).2)
              simp [q, this]) (fun h => absurd (Finset.mem_range.mpr hl0) h)]
        have hqb : (q == c0 * 2 ^ dL + l0) = true := beq_iff_eq.mpr hdm
        simp only [hqb, Bool.and_true]
        have hiff : ((c0 &&& rC) == c0 && (l0 &&& mlHi) == l0 && ((e.1 >>> (dC + dL)) &&& pfx) == (e.1 >>> (dC + dL))) = ((e.1 &&& targetHi) == e.1) := by
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, testBit_sub_iff]
          have hth : ∀ b, Nat.testBit targetHi b = if b < dL then Nat.testBit mlHi b else Nat.testBit mc (b - dL) := fun b => by
            dsimp only [targetHi]; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hb : b < dL
            · simp [hb, show ¬ dL ≤ b by omega]
            · simp [hb, show dL ≤ b by omega, Nat.testBit_lt_two_pow (lt_of_lt_of_le hmlHi (Nat.pow_le_pow_right (by omega : 0 < 2) (show dL ≤ b by omega)))]
          have hq_tb : ∀ b, Nat.testBit q b = (decide (b < dC + dL) && Nat.testBit e.1 b) := fun b => by
            dsimp only [q]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
          have hl0_tb : ∀ b, Nat.testBit l0 b = (decide (b < dL) && Nat.testBit e.1 b) := fun b => by
            dsimp only [l0]; rw [Nat.testBit_mod_two_pow, hq_tb]
            by_cases hb : b < dL
            · simp [hb, show b < dC + dL by omega]
            · simp [hb]
          have hc0_tb : ∀ b, Nat.testBit c0 b = (decide (b < dC) && Nat.testBit e.1 (dL + b)) := fun b => by
            dsimp only [c0]; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, hq_tb]; by_cases hb : b < dC <;> simp [hb, show dL + b < dC + dL ↔ b < dC by omega]
          have hrC_tb : ∀ b, Nat.testBit rC b = (decide (b < dC) && Nat.testBit mc b) := fun b => Nat.testBit_mod_two_pow mc dC b
          constructor
          · rintro ⟨⟨hc', hl'⟩, hp'⟩ b hb; rw [hth b]
            by_cases hbd : b < dL
            · simp only [hbd, ↓reduceIte]; exact hl' b (by simp [hl0_tb, hbd, hb])
            · simp only [hbd, ↓reduceIte]
              by_cases hbc : b - dL < dC
              · have := hc' (b - dL) (by simp [hc0_tb, hbc, show dL + (b - dL) = b by omega, hb])
                rw [hrC_tb, Bool.and_eq_true] at this; exact this.2
              · have := hp' (b - dL - dC) (by rw [Nat.testBit_shiftRight, show dC + dL + (b - dL - dC) = b by omega]; exact hb)
                rw [← hpfx, Nat.testBit_shiftRight, show dC + (b - dL - dC) = b - dL by omega] at this; exact this
          · intro hall; refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, fun b hb => ?_⟩
            · rw [hc0_tb, Bool.and_eq_true, decide_eq_true_eq] at hb
              rw [hrC_tb, Bool.and_eq_true, decide_eq_true_eq]; refine ⟨hb.1, ?_⟩
              have := hall (dL + b) hb.2; rw [hth, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this; exact this
            · rw [hl0_tb, Bool.and_eq_true, decide_eq_true_eq] at hb
              have := hall b hb.2; rwa [hth, ite_eq_left hb.1] at this
            · rw [Nat.testBit_shiftRight] at hb; rw [← hpfx, Nat.testBit_shiftRight]
              have := hall (dC + dL + b) hb; rwa [hth, ite_eq_right (by omega), show dC + dL + b - dL = dC + b by omega] at this
        rw [hiff]
      refine ⟨h1.trans (hterm (fun e => e.2.1) Prod.fst fun uC huC uL huL => ?_),
              h2.trans (hterm (fun e => e.2.2) Prod.snd fun uC huC uL huL => ?_)⟩
      · have hu : uC * 2 ^ dL + uL < 2 ^ (dC + dL) := by rw [Nat.pow_add]; have := Nat.mul_le_mul_right (2 ^ dL) huC; rw [Nat.succ_mul] at this; omega
        have h1' := (hht uC huC uL huL).1; simp only [Nat.zero_add] at h1'
        exact h1'.trans (hfp_raw (uC * 2 ^ dL + uL) hu).1
      · have hu : uC * 2 ^ dL + uL < 2 ^ (dC + dL) := by rw [Nat.pow_add]; have := Nat.mul_le_mul_right (2 ^ dL) huC; rw [Nat.succ_mul] at this; omega
        have h2' := (hht uC huC uL huL).2; simp only [Nat.zero_add] at h2'
        exact h2'.trans (hfp_raw (uC * 2 ^ dL + uL) hu).2
    have hkey_hi : ((mc <<< (12 + dL)) ||| ml) >>> 12 = targetHi := by
      apply Nat.eq_of_testBit_eq; intro b
      dsimp only [targetHi, mlHi]; simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hb : dL ≤ b
      · simp [hb, show 12 + dL ≤ 12 + b by omega, show 12 + b - (12 + dL) = b - dL by omega]
      · simp [hb, show ¬ 12 + dL ≤ 12 + b by omega]
    have hkey_lo : ((mc <<< (12 + dL)) ||| ml) &&& 4095 = mlLo := by
      apply Nat.eq_of_testBit_eq; intro b
      dsimp only [mlLo]; simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hb : b < 12
      · simp [show ¬ 12 + dL ≤ b by omega]
      · have : Nat.testBit 4095 b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 4095 < 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [this]
    have hcap_eq : laneGet cap12 mlLo = laneGet cp.2 (ml % 2 ^ cp.1) := by
      dsimp only [cap12]; rw [Nat.shiftLeft_eq, hd.2 mlLo (by rwa [hpow12])]
      congr 1; dsimp only [mlLo]; rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_mod_of_dvd ml (Nat.pow_dvd_pow 2 (by omega))
    have hsum_bd : ∀ (ls : List (Nat × Nat × Nat)),
        (∀ e ∈ ls, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 44 ∧ laneGet e.2.2 i < 2 ^ 44) →
        ls.length ≤ 16384 →
        evalMonoW (ls.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.1 else 0).sum
                  (ls.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.2 else 0).sum mlLo =
        (ls.map fun e => if (e.1 &&& targetHi) == e.1 then evalMonoW e.2.1 e.2.2 mlLo else 0).sum := by
      intro ls hls hll
      have hp_l := laneGet_list_sum (2 ^ 12) (ls.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.1 else 0)
        (fun x hx => by rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; split_ifs; exact (hls e he).1; exact Nat.two_pow_pos _)
        (fun i hi => by
          have : ∀ (ms : List (Nat × Nat × Nat)),
              (∀ e ∈ ms, laneGet e.2.1 i < 2 ^ 44) →
              ((ms.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.1 else 0).map fun x => laneGet x i).sum ≤ ms.length * 2 ^ 44 := by
            intro ms; induction ms with | nil => intro _; simp | cons e r ih =>
              intro hm; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hih := ih (fun u hu => hm u (List.mem_cons_of_mem _ hu)); have he_m := hm e (List.mem_cons_self ..)
              split_ifs
              · rw [Nat.add_comm (r.length * 2 ^ 44)]; exact Nat.add_le_add he_m.le hih
              · rw [show laneGet 0 i = 0 from by simp [laneGet], Nat.zero_add]; exact Nat.le_trans hih (Nat.le_add_right _ _)
          have := this ls (fun e he => ((hls e he).2.2 i hi).1); omega)
      have hn_l := laneGet_list_sum (2 ^ 12) (ls.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.2 else 0)
        (fun x hx => by rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; split_ifs; exact (hls e he).2.1; exact Nat.two_pow_pos _)
        (fun i hi => by
          have : ∀ (ms : List (Nat × Nat × Nat)),
              (∀ e ∈ ms, laneGet e.2.2 i < 2 ^ 44) →
              ((ms.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.2 else 0).map fun x => laneGet x i).sum ≤ ms.length * 2 ^ 44 := by
            intro ms; induction ms with | nil => intro _; simp | cons e r ih =>
              intro hm; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hih := ih (fun u hu => hm u (List.mem_cons_of_mem _ hu)); have he_m := hm e (List.mem_cons_self ..)
              split_ifs
              · rw [Nat.add_comm (r.length * 2 ^ 44)]; exact Nat.add_le_add he_m.le hih
              · rw [show laneGet 0 i = 0 from by simp [laneGet], Nat.zero_add]; exact Nat.le_trans hih (Nat.le_add_right _ _)
          have := this ls (fun e he => ((hls e he).2.2 i hi).2); omega)
      unfold evalMonoW
      have hrew : ∀ t ∈ Finset.range (2 ^ 12),
          (if (t &&& mlLo) == t then (laneGet (ls.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.1 else 0).sum t : Int) -
            (laneGet (ls.map fun e => if (e.1 &&& targetHi) == e.1 then e.2.2 else 0).sum t : Int) else 0) =
          (ls.map fun e => if (e.1 &&& targetHi) == e.1 then if (t &&& mlLo) == t then (laneGet e.2.1 t : Int) - (laneGet e.2.2 t : Int) else 0 else 0).sum := fun t ht => by
        have ht' := Finset.mem_range.mp ht; rw [hp_l.2 t ht', hn_l.2 t ht']
        clear hls hll hp_l hn_l; induction ls with
        | nil => simp
        | cons e r ih =>
            have hl0 : laneGet 0 t = 0 := by simp [laneGet]
            by_cases ht1 : (t &&& mlLo) == t
            · simp only [ht1, ↓reduceIte] at ih ⊢
              by_cases he1 : (e.1 &&& targetHi) == e.1
              · simp only [he1, ↓reduceIte, List.map_cons, List.sum_cons, Int.natCast_add, ← ih]; ring
              · simp only [List.map_cons, List.sum_cons, he1, Bool.false_eq_true, ↓reduceIte, hl0, zero_add]; exact ih
            · simp only [ht1, Bool.false_eq_true, ↓reduceIte, ite_self] at ih
              simp only [ht1, Bool.false_eq_true, ↓reduceIte, ite_self, List.map_cons, List.sum_cons, zero_add]; exact ih
      rw [Finset.sum_congr rfl hrew]
      clear hls hll hp_l hn_l hrew; induction ls with
      | nil => simp
      | cons e r ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]; split_ifs <;> simp
    refine ⟨hcp.1, ?_⟩
    rw [evalWM, hkey_hi, hkey_lo, ← hsum_bd unp hunp_ok (hunp_len ▸ hlen), ← hpos_eq.1, ← hpos_eq.2, ← hcap_eq]
    exact hleaf
  · have hcpf : (decide (cp.1 ≤ kB) && allLanesLt62N (64 <<< cp.1) (ttbMaskOf cp.1) cp.2) = false :=
      Bool.eq_false_iff.mpr fun hc => hcp (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hc)
    simp only [hcpf, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true

/-! ## 5. `checkAggShard_sound` -/

def trSideEval (tp sideP : Nat) (u0 : List Nat) (posSgn : Bool) (tPos tNeg : Nat) (mC mCL : Nat) : Int :=
  if sideP != tp then 0
  else
    let nC := probeNC tp; let nL := probeNL tp
    let symC := probeSymC tp; let lOrd := probeLOrder tp
    let pW := if posSgn then tPos else tNeg
    let nW := if posSgn then tNeg else tPos
    let hasL := u0.any (fun v => decide (nC ≤ v ∧ v < nC + nL))
    let hasR := u0.any (fun v => decide (nC + nL ≤ v))
    let u1 := u0.map (applySym nC nL symC)
    if !hasL && !hasR then
      evalMonoW pW nW (compressBits u0 mC) + evalMonoW pW nW (compressBits u1 mC)
    else
      let tup := if hasL then u0 else u1
      let tgt := tup.map (fun v => if v < nC then v + nL else findIdx lOrd (v - nC))
      evalMonoW pW nW (compressBits tgt mCL)

def trSideEvalC (tp sideP : Nat) (u0 : List Nat) (posSgn : Bool) (tPos tNeg mC : Nat) : Int :=
  if sideP != tp then 0
  else
    let nC := probeNC tp; let nL := probeNL tp; let symC := probeSymC tp
    let pW := if posSgn then tPos else tNeg; let nW := if posSgn then tNeg else tPos
    let hasL := u0.any (fun v => decide (nC ≤ v ∧ v < nC + nL))
    let hasR := u0.any (fun v => decide (nC + nL ≤ v))
    if !hasL && !hasR then evalMonoW pW nW (compressBits u0 mC) + evalMonoW pW nW (compressBits (u0.map (applySym nC nL symC)) mC)
    else 0

def trSideEvalCL (tp sideP : Nat) (u0 : List Nat) (posSgn : Bool) (tPos tNeg mCL : Nat) : Int :=
  if sideP != tp then 0
  else
    let nC := probeNC tp; let nL := probeNL tp; let symC := probeSymC tp; let lOrd := probeLOrder tp
    let pW := if posSgn then tPos else tNeg; let nW := if posSgn then tNeg else tPos
    let hasL := u0.any (fun v => decide (nC ≤ v ∧ v < nC + nL))
    let hasR := u0.any (fun v => decide (nC + nL ≤ v))
    if !hasL && !hasR then 0
    else
      let tup := if hasL then u0 else u0.map (applySym nC nL symC)
      evalMonoW pW nW (compressBits (tup.map (fun v => if v < nC then v + nL else findIdx lOrd (v - nC))) mCL)

theorem findIdx_inj {xs : List Nat} (hperm : ∀ j < xs.length, xs.getD j 0 < xs.length ∧ xs.elem j = true)
    {a b : Nat} (ha : a < xs.length) (hb : b < xs.length) (heq : findIdx xs a = findIdx xs b) : a = b := by
  have hget : ∀ (ys : List Nat) (v idx : Nat), v ∈ ys → ys.getD (findIdxAux ys v idx - idx) 0 = v := by
    intro ys; induction ys with
    | nil => intro _ _ h; simp at h
    | cons x r ih =>
        intro v idx hv; simp only [findIdxAux]
        by_cases hxv : x == v
        · simp [beq_iff_eq.mp hxv]
        · have hne : x ≠ v := fun hc => hxv (beq_iff_eq.mpr hc)
          have hvr : v ∈ r := by rcases List.mem_cons.mp hv with rfl | h; exact absurd rfl hne; exact h
          have hge : ∀ (zs : List Nat) (j : Nat), v ∈ zs → j ≤ findIdxAux zs v j := by
            intro zs; induction zs with
            | nil => intro _ h; simp at h
            | cons z zr ihz =>
                intro j h; simp only [findIdxAux]; split_ifs with hzv
                · exact le_rfl
                · rcases List.mem_cons.mp h with rfl | hzr
                  · exact absurd rfl (fun hc => hzv (beq_iff_eq.mpr hc))
                  · have := ihz (j + 1) hzr; omega
          have hge' := hge r (idx + 1) hvr
          simp only [hxv, Bool.false_eq_true, ↓reduceIte]
          have hs := ih v (idx + 1) hvr
          have hidx : findIdxAux r v (idx + 1) - idx = (findIdxAux r v (idx + 1) - (idx + 1)) + 1 := by omega
          rwa [hidx, List.getD_cons_succ]
  have h1 := hget xs a 0 (List.elem_iff.mp (hperm a ha).2)
  have h2 := hget xs b 0 (List.elem_iff.mp (hperm b hb).2)
  simp only [Nat.sub_zero] at h1 h2; unfold findIdx at heq; rw [heq, h2] at h1; exact h1.symm

theorem probe_sym_lOrd_ok (tp : Nat) (htp : tp < 3) :
    let nC := probeNC tp; let nL := probeNL tp; let symC := probeSymC tp; let lOrd := probeLOrder tp
    (probeCoords tp).length = nC + nL + nL ∧ lOrd.length = nL ∧
    (∀ i < nC, symC.getD i 0 < nC ∧ symC.getD (symC.getD i 0) 0 = i) ∧
    (∀ j < nL, lOrd.getD j 0 < nL ∧ lOrd.elem j = true) := by
  have hchk : (List.range 3).all (fun p =>
      let nC := probeNC p; let nL := probeNL p; let symC := probeSymC p; let lOrd := probeLOrder p
      decide ((probeCoords p).length = nC + nL + nL ∧ lOrd.length = nL) &&
      ((List.range nC).all fun i => decide (symC.getD i 0 < nC ∧ symC.getD (symC.getD i 0) 0 = i)) &&
      ((List.range nL).all fun j => decide (lOrd.getD j 0 < nL) && lOrd.elem j)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hchk tp (List.mem_range.mpr htp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hp
  exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

theorem checkAggShard_sound (tp : Nat) (htp : tp < 3)
    (trs : List (Nat × Nat × List Nat × List Nat × Nat × Nat))
    (expC expCL : List (Nat × List (Nat × Nat)))
    (htrs_len : trs.length ≤ 24) (htrs_ok : trs.all checkOneTrW = true)
    (heC_len : expC.length ≤ 32768) (heCL_len : expCL.length ≤ 32768)
    (hok : checkAggShard tp trs expC expCL = true) :
    (∀ mC, evalWM (unpackWMSparse expC) mC =
      (trs.map fun tr => trSideEvalC tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mC +
                         trSideEvalC tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mC).sum) ∧
    (∀ mCL, evalWM (unpackWMSparse expCL) mCL =
      (trs.map fun tr => trSideEvalCL tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mCL +
                         trSideEvalCL tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mCL).sum) := by
  obtain ⟨hclen, hllen, hsym, hlOrd⟩ := probe_sym_lOrd_ok tp htp
  have hsym_inj : ∀ a b, a < probeNC tp + probeNL tp + probeNL tp → b < probeNC tp + probeNL tp + probeNL tp →
      applySym (probeNC tp) (probeNL tp) (probeSymC tp) a = applySym (probeNC tp) (probeNL tp) (probeSymC tp) b → a = b := fun a b ha hb heq => by
    unfold applySym at heq
    by_cases ha1 : a < probeNC tp <;> by_cases hb1 : b < probeNC tp <;> simp only [ha1, hb1, ↓reduceIte] at heq
    · have := congrArg (fun x => (probeSymC tp).getD x 0) heq; rw [(hsym a ha1).2, (hsym b hb1).2] at this; exact this
    · have := (hsym a ha1).1; split_ifs at heq <;> omega
    · have := (hsym b hb1).1; split_ifs at heq <;> omega
    · split_ifs at heq <;> omega
  have hside : ∀ (sideP : Nat) (u0 : List Nat) (posSgn : Bool) (tP tN : Nat),
      u0.Nodup → u0.length ≤ 12 → (∀ v ∈ u0, v < (probeCoords sideP).length) →
      !(u0.any (fun i => decide (probeNC sideP ≤ i ∧ i < probeNC sideP + probeNL sideP)) &&
        u0.any (fun i => decide (probeNC sideP + probeNL sideP ≤ i))) = true →
      tP < 2 ^ (64 * 2 ^ u0.length) → tN < 2 ^ (64 * 2 ^ u0.length) →
      (∀ i < 2 ^ 12, laneGet tP i < 2 ^ 32 ∧ laneGet tN i < 2 ^ 32) →
      let s := trSideWM tp sideP u0 posSgn tP tN
      s.1.flatten.length ≤ 2 * 4096 ∧ s.2.flatten.length ≤ 4096 ∧
      (∀ e ∈ s.1.flatten ++ s.2.flatten, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
        ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 32 ∧ laneGet e.2.2 i < 2 ^ 32) ∧
      (∀ mC, evalWM s.1.flatten mC = trSideEvalC tp sideP u0 posSgn tP tN mC) ∧
      (∀ mCL, evalWM s.2.flatten mCL = trSideEvalCL tp sideP u0 posSgn tP tN mCL) := by
    intro sideP u0 posSgn tP tN hnd hlen hbd hwing htP htN hl
    unfold trSideWM trSideEvalC trSideEvalCL
    by_cases hne : sideP != tp
    · simp only [hne, ↓reduceIte, List.flatten_nil, List.append_nil, List.not_mem_nil, false_implies, implies_true, evalWM, List.map_nil, List.sum_nil, and_self]; exact ⟨Nat.zero_le _, Nat.zero_le _, trivial⟩
    · have hse : sideP = tp := by rw [bne_iff_ne, not_not] at hne; exact hne
      subst sideP; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      set pW := if posSgn then tP else tN; set nW := if posSgn then tN else tP
      have hpW : pW < 2 ^ (64 * 2 ^ u0.length) := by cases posSgn <;> simpa [pW]
      have hnW : nW < 2 ^ (64 * 2 ^ u0.length) := by cases posSgn <;> simpa [nW]
      have hlW : ∀ i < 2 ^ 12, laneGet pW i < 2 ^ 32 ∧ laneGet nW i < 2 ^ 32 := fun i hi => by
        cases posSgn; exact ⟨(hl i hi).2, (hl i hi).1⟩; exact hl i hi
      have h2k : 2 ^ u0.length ≤ 4096 := Nat.pow_le_pow_right (by omega) hlen
      have hu1_nd : (u0.map (applySym (probeNC tp) (probeNL tp) (probeSymC tp))).Nodup :=
        List.nodup_map_iff_inj_on hnd |>.mpr fun a ha b hb heq => hsym_inj a b (hclen ▸ hbd a ha) (hclen ▸ hbd b hb) heq
      set hasL := u0.any (fun v => decide (probeNC tp ≤ v ∧ v < probeNC tp + probeNL tp))
      set hasR := u0.any (fun v => decide (probeNC tp + probeNL tp ≤ v))
      by_cases hC : (!hasL && !hasR) = true
      · have s0 := sideToWM_sound u0 pW nW hnd hlen hpW hnW hlW
        have s1 := sideToWM_sound _ pW nW hu1_nd (by simpa using hlen) (by simpa using hpW) (by simpa using hnW) hlW
        have hs0l : (sideToWM u0 pW nW).length ≤ 2 ^ u0.length := s0.1
        have hs1l : (sideToWM (u0.map (applySym (probeNC tp) (probeNL tp) (probeSymC tp))) pW nW).length ≤ 2 ^ u0.length := by simpa using s1.1
        simp only [hC, ↓reduceIte]
        refine ⟨by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]; exact le_trans (Nat.add_le_add hs0l hs1l) (by rw [Nat.two_mul]; exact Nat.add_le_add h2k h2k),
          by simp, fun e he => ?_,
          fun mC => by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, evalWM_append, s0.2.2, s1.2.2],
          fun _ => by simp only [List.flatten_nil, evalWM, List.map_nil, List.sum_nil]⟩
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at he
        rcases he with h1 | h2; exact s0.2.1 e h1; exact s1.2.1 e h2
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        set tup := if hasL then u0 else u0.map (applySym (probeNC tp) (probeNL tp) (probeSymC tp))
        have htup_nd : tup.Nodup := by dsimp only [tup]; by_cases hL : hasL = true <;> simp [hL, hnd, hu1_nd]
        have htup_len : tup.length = u0.length := by dsimp only [tup]; by_cases hL : hasL = true <;> simp [hL]
        have htup_bd : ∀ v ∈ tup, v < probeNC tp + probeNL tp := by
          dsimp only [tup]; by_cases hL : hasL = true
          · simp only [hL]
            intro v hv; have hvb : v < probeNC tp + probeNL tp + probeNL tp := hclen ▸ hbd v hv
            by_contra hge; have hR : hasR = true := List.any_eq_true.mpr ⟨v, hv, decide_eq_true (by omega)⟩
            rw [hL, hR] at hwing; exact Bool.false_ne_true hwing
          · simp only [hL]
            intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
            have hwb : w < probeNC tp + probeNL tp + probeNL tp := hclen ▸ hbd w hw
            unfold applySym; split_ifs with hw1 hw2
            · exact lt_of_lt_of_le (hsym w hw1).1 (Nat.le_add_right _ _)
            · exfalso; exact hL (List.any_eq_true.mpr ⟨w, hw, decide_eq_true ⟨by omega, hw2⟩⟩)
            · omega
        set tgt := tup.map (fun v => if v < probeNC tp then v + probeNL tp else findIdx (probeLOrder tp) (v - probeNC tp))
        have htgt_nd : tgt.Nodup := by
          refine (List.nodup_map_iff_inj_on htup_nd).mpr fun a ha b hb heq => ?_
          have hab := htup_bd a ha; have hbb := htup_bd b hb
          have hfi_lt : ∀ x < probeNL tp, findIdx (probeLOrder tp) x < probeNL tp := fun x hx => by
            have hxm : x ∈ probeLOrder tp := List.elem_iff.mp (hlOrd x hx).2
            rw [← hllen]; dsimp only [findIdx]
            have haux : ∀ (ys : List Nat) (idx : Nat), x ∈ ys → findIdxAux ys x idx < idx + ys.length := by
              intro ys; induction ys with | nil => intro _ h; simp at h | cons y r ih =>
                intro idx h; simp only [findIdxAux]; split_ifs with hxy
                · simp
                · rcases List.mem_cons.mp h with rfl | hr
                  · exact absurd rfl (fun hc => hxy (beq_iff_eq.mpr hc))
                  · have := ih (idx + 1) hr; simp; omega
            simpa using haux (probeLOrder tp) 0 hxm
          split_ifs at heq with h1 h2 h3
          · omega
          · have := hfi_lt (b - probeNC tp) (by omega); omega
          · have := hfi_lt (a - probeNC tp) (by omega); omega
          · have := findIdx_inj (by rwa [hllen]) (a := a - probeNC tp) (b := b - probeNC tp) (by omega) (by omega) heq; omega
        have htgt_len : tgt.length = u0.length := by simp [tgt, htup_len]
        have s1 := sideToWM_sound tgt pW nW htgt_nd (by omega) (by rwa [htgt_len]) (by rwa [htgt_len]) hlW
        have hs1l : (sideToWM tgt pW nW).length ≤ 2 ^ u0.length := by have h := s1.1; rwa [htgt_len] at h
        refine ⟨by change ([], [sideToWM tgt pW nW]).1.flatten.length ≤ _; simp,
          by rw [List.flatten_singleton]; exact le_trans hs1l h2k,
          fun e he => by
            have he' : e ∈ sideToWM tgt pW nW := by
              change e ∈ ([] : List (List (Nat × Nat × Nat))).flatten ++ [sideToWM tgt pW nW].flatten at he
              rwa [List.flatten_nil, List.nil_append, List.flatten_singleton] at he
            exact s1.2.1 e he',
          fun _ => by simp only [List.flatten_nil, evalWM, List.map_nil, List.sum_nil],
          fun mCL => by simp only [List.flatten_singleton]; exact s1.2.2 mCL⟩
  have htr_ok : ∀ tr ∈ trs,
      tr.2.2.1.Nodup ∧ tr.2.2.2.1.Nodup ∧ tr.2.2.1.length ≤ 12 ∧ tr.2.2.2.1.length = tr.2.2.1.length ∧
      (∀ v ∈ tr.2.2.1, v < (probeCoords tr.1).length) ∧ (∀ v ∈ tr.2.2.2.1, v < (probeCoords tr.2.1).length) ∧
      !(tr.2.2.1.any (fun i => decide (probeNC tr.1 ≤ i ∧ i < probeNC tr.1 + probeNL tr.1)) &&
        tr.2.2.1.any (fun i => decide (probeNC tr.1 + probeNL tr.1 ≤ i))) = true ∧
      !(tr.2.2.2.1.any (fun i => decide (probeNC tr.2.1 ≤ i ∧ i < probeNC tr.2.1 + probeNL tr.2.1)) &&
        tr.2.2.2.1.any (fun i => decide (probeNC tr.2.1 + probeNL tr.2.1 ≤ i))) = true ∧
      tr.2.2.2.2.1 < 2 ^ (64 * 2 ^ tr.2.2.1.length) ∧ tr.2.2.2.2.2 < 2 ^ (64 * 2 ^ tr.2.2.1.length) ∧
      (∀ i < 2 ^ 12, laneGet tr.2.2.2.2.1 i < 2 ^ 32 ∧ laneGet tr.2.2.2.2.2 i < 2 ^ 32) := by
    intro tr htr
    have h1 := List.all_eq_true.mp htrs_ok tr htr
    unfold checkOneTrW at h1; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.shiftLeft_eq, Nat.one_mul, and_assoc] at h1
    obtain ⟨_, _, hkl, hndu, hndv, hbdu, hbdv, hcg_b, hwu, hwv, hp_lt, hn_lt, htp32, htn32⟩ := h1
    have hcg := (checkPairListCong_sound _ _ hcg_b).1; simp at hcg
    have hpow12 : 64 * 2 ^ tr.2.2.1.length ≤ 64 * 2 ^ 12 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) hkl)
    have hp12 : tr.2.2.2.2.1 < 2 ^ totBits12 := lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right (by omega) hpow12)
    have hn12 : tr.2.2.2.2.2 < 2 ^ totBits12 := lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by omega) hpow12)
    have hmP := allLanesLtMask12_sound (bits := 32) (by omega) (by
      unfold allLanesLtMask12; simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul]; exact ⟨hp12, htp32⟩)
    have hmN := allLanesLtMask12_sound (bits := 32) (by omega) (by
      unfold allLanesLtMask12; simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul]; exact ⟨hn12, htn32⟩)
    exact ⟨isNodupNat_sound _ hndu, isNodupNat_sound _ hndv,
      hkl, hcg.symm, hbdu, hbdv, hwu, hwv, hp_lt, hn_lt, fun i hi => ⟨hmP.2 i hi, hmN.2 i hi⟩⟩
  have hfold : ∀ (ls : List (Nat × Nat × List Nat × List Nat × Nat × Nat))
      (st : List (List (Nat × Nat × Nat)) × List (List (Nat × Nat × Nat))),
      (∀ tr ∈ ls, tr ∈ trs) →
      let r := ls.foldl (fun (st : List (List (Nat × Nat × Nat)) × List (List (Nat × Nat × Nat))) tr =>
        if tr.1 != tp && tr.2.1 != tp then st
        else
          let s1 := trSideWM tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2
          let s2 := trSideWM tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2
          (s1.1 ++ s2.1 ++ st.1, s1.2 ++ s2.2 ++ st.2)) st
      r.1.flatten.length ≤ ls.length * (4 * 4096) + st.1.flatten.length ∧
      r.2.flatten.length ≤ ls.length * (2 * 4096) + st.2.flatten.length ∧
      (∀ e ∈ r.1.flatten ++ r.2.flatten, e ∈ st.1.flatten ++ st.2.flatten ∨
        (e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 32 ∧ laneGet e.2.2 i < 2 ^ 32)) ∧
      (∀ mC, evalWM r.1.flatten mC = evalWM st.1.flatten mC +
        (ls.map fun tr => trSideEvalC tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mC +
                           trSideEvalC tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mC).sum) ∧
      (∀ mCL, evalWM r.2.flatten mCL = evalWM st.2.flatten mCL +
        (ls.map fun tr => trSideEvalCL tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mCL +
                           trSideEvalCL tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mCL).sum) := by
    intro ls; induction ls with
    | nil => intro st _; exact ⟨by simp, by simp, fun _ h => Or.inl h, fun _ => by simp, fun _ => by simp⟩
    | cons tr rest ih =>
        intro st hls
        obtain ⟨hnd1, hnd2, hk1, hk2, hbd1, hbd2, hw1, hw2, htp1, htn1, htl1⟩ := htr_ok tr (hls tr (List.mem_cons_self ..))
        simp only [List.foldl_cons]
        by_cases hskip : tr.1 != tp && tr.2.1 != tp
        · simp only [Bool.and_eq_true] at hskip
          simp only [hskip.1, hskip.2, Bool.and_self, ↓reduceIte]
          obtain ⟨l1, l2, hm, e1, e2⟩ := ih st (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          have hskip_le : ∀ {x m c s : Nat}, x ≤ m * c + s → x ≤ (m + 1) * c + s := fun {x m c s} h => by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_trans h (Nat.add_le_add_right (Nat.le_add_right _ _) _)
          refine ⟨by rw [List.length_cons]; exact hskip_le l1,
            by rw [List.length_cons]; exact hskip_le l2, hm,
            fun mC => by rw [e1]; simp only [List.map_cons, List.sum_cons, trSideEvalC, hskip.1, hskip.2, ↓reduceIte, add_zero, zero_add],
            fun mCL => by rw [e2]; simp only [List.map_cons, List.sum_cons, trSideEvalCL, hskip.1, hskip.2, ↓reduceIte, add_zero, zero_add]⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          have hs1 := hside tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 hnd1 hk1 hbd1 hw1 htp1 htn1 htl1
          have hs2 := hside tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 hnd2 (by omega) hbd2 hw2 (by rw [hk2]; exact htp1) (by rw [hk2]; exact htn1) htl1
          obtain ⟨l1, l2, hm, e1, e2⟩ := ih _ (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          have hstep_le : ∀ {x m c a b s : Nat}, x ≤ m * c + (a + b + s) → a + b ≤ c → x ≤ (m + 1) * c + s := fun {x m c a b s} h hab => by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]; exact Nat.le_trans h (Nat.add_le_add_left (Nat.add_le_add_right hab s) (m * c))
          set s1w := trSideWM tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2
          set s2w := trSideWM tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2
          have hs1l1 : s1w.1.flatten.length ≤ 2 * 4096 := hs1.1
          have hs2l1 : s2w.1.flatten.length ≤ 2 * 4096 := hs2.1
          have hs1l2 : s1w.2.flatten.length ≤ 4096 := hs1.2.1
          have hs2l2 : s2w.2.flatten.length ≤ 4096 := hs2.2.1
          have l1' : (rest.foldl (fun (st : List (List (Nat × Nat × Nat)) × List (List (Nat × Nat × Nat))) tr =>
              if tr.1 != tp && tr.2.1 != tp then st
              else
                let s1 := trSideWM tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2
                let s2 := trSideWM tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2
                (s1.1 ++ s2.1 ++ st.1, s1.2 ++ s2.2 ++ st.2))
              (s1w.1 ++ s2w.1 ++ st.1, s1w.2 ++ s2w.2 ++ st.2)).1.flatten.length ≤
              rest.length * (4 * 4096) + (s1w.1.flatten.length + s2w.1.flatten.length + st.1.flatten.length) := by
            rw [← List.length_append, ← List.length_append, ← List.flatten_append, ← List.flatten_append]; exact l1
          have l2' : (rest.foldl (fun (st : List (List (Nat × Nat × Nat)) × List (List (Nat × Nat × Nat))) tr =>
              if tr.1 != tp && tr.2.1 != tp then st
              else
                let s1 := trSideWM tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2
                let s2 := trSideWM tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2
                (s1.1 ++ s2.1 ++ st.1, s1.2 ++ s2.2 ++ st.2))
              (s1w.1 ++ s2w.1 ++ st.1, s1w.2 ++ s2w.2 ++ st.2)).2.flatten.length ≤
              rest.length * (2 * 4096) + (s1w.2.flatten.length + s2w.2.flatten.length + st.2.flatten.length) := by
            rw [← List.length_append, ← List.length_append, ← List.flatten_append, ← List.flatten_append]; exact l2
          refine ⟨by rw [List.length_cons]; exact hstep_le (c := 4 * 4096) l1' (Nat.le_trans (Nat.add_le_add hs1l1 hs2l1) (by decide)),
            by rw [List.length_cons]; exact hstep_le (c := 2 * 4096) l2' (Nat.le_trans (Nat.add_le_add hs1l2 hs2l2) (by decide)),
            fun e he => by
              rcases hm e he with h | h
              · simp only [List.flatten_append, List.mem_append] at h
                rcases h with ((a | b) | c) | ((a | b) | c)
                · exact Or.inr (hs1.2.2.1 e (List.mem_append_left _ a))
                · exact Or.inr (hs2.2.2.1 e (List.mem_append_left _ b))
                · exact Or.inl (List.mem_append_left _ c)
                · exact Or.inr (hs1.2.2.1 e (List.mem_append_right _ a))
                · exact Or.inr (hs2.2.2.1 e (List.mem_append_right _ b))
                · exact Or.inl (List.mem_append_right _ c)
              · exact Or.inr h,
            fun mC => by
              have h1 : evalWM (trSideWM tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2).1.flatten mC =
                  trSideEvalC tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mC := hs1.2.2.2.1 mC
              have h2 : evalWM (trSideWM tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2).1.flatten mC =
                  trSideEvalC tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mC := hs2.2.2.2.1 mC
              rw [e1]; dsimp only; simp only [List.flatten_append, evalWM_append, List.map_cons, List.sum_cons, h1, h2]; ring,
            fun mCL => by
              have h1 : evalWM (trSideWM tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2).2.flatten mCL =
                  trSideEvalCL tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 mCL := hs1.2.2.2.2 mCL
              have h2 : evalWM (trSideWM tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2).2.flatten mCL =
                  trSideEvalCL tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2 mCL := hs2.2.2.2.2 mCL
              rw [e2]; dsimp only; simp only [List.flatten_append, evalWM_append, List.map_cons, List.sum_cons, h1, h2]; ring⟩
  set res := trs.foldl (fun (st : List (List (Nat × Nat × Nat)) × List (List (Nat × Nat × Nat))) tr =>
    if tr.1 != tp && tr.2.1 != tp then st
    else
      let s1 := trSideWM tp tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2
      let s2 := trSideWM tp tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2
      (s1.1 ++ s2.1 ++ st.1, s1.2 ++ s2.2 ++ st.2)) ([], [])
  obtain ⟨fl1, fl2, fm, fe1, fe2⟩ := hfold trs ([], []) (fun _ h => h)
  unfold checkAggShard at hok
  obtain ⟨hok12, hok3⟩ := (Bool.and_eq_true _ _).mp hok
  obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok12
  obtain ⟨hok1a, hok1b⟩ := (Bool.and_eq_true _ _).mp hok1
  have hlen_n : ∀ s, (unpackWMSparseNeg s).length = s.length := fun s => by induction s <;> simp [unpackWMSparseNeg, *]
  have hec_ok := wmOk_of_topMask (bits := 48) (by omega) hok1a
  have hecl_ok := wmOk_of_topMask (bits := 48) (by omega) hok1b
  have hfl1_le : res.1.flatten.length ≤ trs.length * (4 * 4096) := by simpa [res] using fl1
  have hfl2_le : res.2.flatten.length ≤ trs.length * (2 * 4096) := by simpa [res] using fl2
  have hsm_C : wmSumLt (2 ^ 64) (unpackWMSparseNeg expC ++ res.1.flatten) :=
    wmSumLt_add_of
      (wmSumLt_of_each_gen hec_ok (M := 2 ^ 63) (by rw [hlen_n]; exact le_trans (Nat.mul_le_mul_right (2 ^ 48) heC_len) (by decide)) (by decide))
      (wmSumLt_of_each_gen (fun e he => by rcases fm e (List.mem_append_left _ he) with h | h; simp at h; exact h)
        (M := 2 ^ 63) (le_trans (Nat.mul_le_mul_right (2 ^ 32) (le_trans hfl1_le (Nat.mul_le_mul_right (4 * 4096) htrs_len))) (by decide)) (by decide)) (by decide)
  have hsm_CL : wmSumLt (2 ^ 64) (unpackWMSparseNeg expCL ++ res.2.flatten) :=
    wmSumLt_add_of
      (wmSumLt_of_each_gen hecl_ok (M := 2 ^ 63) (by rw [hlen_n]; exact le_trans (Nat.mul_le_mul_right (2 ^ 48) heCL_len) (by decide)) (by decide))
      (wmSumLt_of_each_gen (fun e he => by rcases fm e (List.mem_append_right _ he) with h | h; simp at h; exact h)
        (M := 2 ^ 63) (le_trans (Nat.mul_le_mul_right (2 ^ 32) (le_trans hfl2_le (Nat.mul_le_mul_right (2 * 4096) htrs_len))) (by decide)) (by decide)) (by decide)
  obtain ⟨hmC, _⟩ := mergeAllWM_sound (unpackWMSparseNeg expC :: res.1) (by simpa [List.flatten_cons] using hsm_C)
  obtain ⟨hmCL, _⟩ := mergeAllWM_sound (unpackWMSparseNeg expCL :: res.2) (by simpa [List.flatten_cons] using hsm_CL)
  have hzC := checkWMZero_sound _ hok2
  have hzCL := checkWMZero_sound _ hok3
  refine ⟨fun mC => ?_, fun mCL => ?_⟩
  · have hcf : ∀ k, wmCoeff (unpackWMSparse expC) k = wmCoeff res.1.flatten k := fun k => by
      have h0 : wmCoeff (mergeAllWM (unpackWMSparseNeg expC :: res.1)) k = 0 := hzC k
      simp only [wmCoeff, (hmC k).1, (hmC k).2, List.flatten_cons, wmCoeffP_append, wmCoeffN_append, Int.natCast_add] at h0
      have hn := unpackWMSparseNeg_coeff expC k; simp only [wmCoeff] at hn ⊢; omega
    rw [evalWM_eq_of_wmCoeff_eq hcf mC, fe1 mC]; simp [evalWM]
  · have hcf : ∀ k, wmCoeff (unpackWMSparse expCL) k = wmCoeff res.2.flatten k := fun k => by
      have h0 : wmCoeff (mergeAllWM (unpackWMSparseNeg expCL :: res.2)) k = 0 := hzCL k
      simp only [wmCoeff, (hmCL k).1, (hmCL k).2, List.flatten_cons, wmCoeffP_append, wmCoeffN_append, Int.natCast_add] at h0
      have hn := unpackWMSparseNeg_coeff expCL k; simp only [wmCoeff] at hn ⊢; omega
    rw [evalWM_eq_of_wmCoeff_eq hcf mCL, fe2 mCL]; simp [evalWM]

end C100a
