module

public import C100a.SwarCoreSound
public import C100a.ProbeHelpers
public import C100a.BochnerData
public import C100a.CoordsV2
import Mathlib.Tactic

/-!
# Combinatorial, Geometric & Hypermetric Checks for `C_100a v2.1`

Uses `4096`-lane `Nat` accumulators (`pos, neg`) for zero-recursion `decide +kernel` checks.
-/

@[expose] public section

namespace C100a

def AvoidsUnitTri2 (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, sqDist2 p q = 1 → sqDist2 q r = 1 → sqDist2 p r ≠ 1

theorem comb_accounting_ok :
    decide (eInt = vInt.sum - c0Int ∧
            aInt = c0Int + cInInt.sum ∧
            0 < aInt ∧
            0 < bInt ∧
            0 < 2 * aInt * boundNum + eInt * boundDen ∧
            bInt * boundDen * boundDen < aInt * boundNum * boundNum + eInt * boundNum * boundDen) = true := by
  decide +kernel

def pqPosOkBool : Bool :=
  pairClassesPQ.all fun p =>
    if 0 ≤ p.2 then decide (0 < p.1 + 5 * p.2)
    else decide (0 < p.1 ∧ 33 * p.2 * p.2 < p.1 * p.1)

theorem pqPosOk : pqPosOkBool = true := by decide +kernel

theorem pqVal_pos {pq : Int × Int} (h : pq ∈ pairClassesPQ) :
    0 < ((pq.1 : ℝ) + (pq.2 : ℝ) * Real.sqrt 33) := by
  have hb := List.all_eq_true.mp pqPosOk pq h
  have hs_lo : (5 : ℝ) ≤ Real.sqrt 33 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs_sq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  by_cases hp2 : (0 : Int) ≤ pq.2
  · simp only [hp2, ↓reduceIte, decide_eq_true_eq] at hb
    have h1 : (0 : ℝ) < (pq.1 : ℝ) + 5 * (pq.2 : ℝ) := by exact_mod_cast hb
    have h2 : (0 : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hp2
    nlinarith
  · simp only [hp2, ↓reduceIte, decide_eq_true_eq] at hb
    have h1 : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hb.1
    have h2 : 33 * (pq.2 : ℝ) * (pq.2 : ℝ) < (pq.1 : ℝ) * (pq.1 : ℝ) := by exact_mod_cast hb.2
    nlinarith

def pqIdxAux : List (Int × Int) → Nat → Int → Int → Int
  | [], _, _, _ => -1
  | (a, b) :: r, i, p, q => if a == p && b == q then i else pqIdxAux r (i + 1) p q

def pqIdx (p q : Int) : Int := pqIdxAux pairClassesPQ 0 p q

/-- Accumulate signed weight `dv` into lane `idx` (`idx < 4096`) of `(pos, neg)` `Nat`s. -/
def addLanePN (pn : Nat × Nat) (idx : Nat) (dv : Int) : Nat × Nat :=
  let sh := 64 * idx
  if 0 ≤ dv then (pn.1 + (dv.toNat <<< sh), pn.2)
  else (pn.1, pn.2 + ((-dv).toNat <<< sh))

def foldProbePN (cs : List (Int × Int × Int × Int)) (ps : List (Nat × Nat × Int)) : Bool × Nat × Nat :=
  ps.foldl (fun st e =>
    if !st.1 then st
    else
      let pq := dist2V2Pure (cs.getD e.1 (0,0,0,0)) (cs.getD e.2.1 (0,0,0,0))
      let ex := (pq.1 * (radDen : Int)) % 1296 == 0 && (pq.2 * (radDen : Int)) % 1296 == 0
      let idx := pqIdx (pq.1 * (radDen : Int) / 1296) (pq.2 * (radDen : Int) / 1296)
      let ok := decide (e.1 < cs.length ∧ e.2.1 < cs.length ∧ e.2.2.natAbs < 1 <<< 44) && ex && decide (0 ≤ idx)
      let pn := if 0 ≤ idx then addLanePN st.2 idx.toNat e.2.2 else st.2
      (ok, pn)) (true, 0, 0)

def foldG2dPN : List (Nat × Int × List (Int × Int) × List Int) → Bool × Int × Nat × Nat → Bool × Int × Nat × Nat
  | [], st => st
  | (den, lam, pts, bv) :: rest, st0 =>
      let okLen := st0.1 && decide (0 < den ∧ 0 ≤ lam ∧ lam < 1 <<< 44 ∧ pts.length == bv.length ∧ pts.length < 64) &&
        bv.all (fun b => b == -1 || b == 1) &&
        pts.all (fun p => decide (p.1 * p.1 + p.2 * p.2 ≤ 25 * (den : Int) * (den : Int)))
      let s1 := bv.foldl (fun s b => if b == -1 then s - lam else s) st0.2.1
      let m := pts.length
      let d2 : Int := (den : Int) * (den : Int)
      let res := (List.range m).foldl (fun stI i =>
        let pi := pts.getD i (0, 0); let bi := bv.getD i 0
        (List.range (m - (i + 1))).foldl (fun stJ d =>
          let j := i + 1 + d
          let pj := pts.getD j (0, 0); let bj := bv.getD j 0
          let dx := pi.1 - pj.1; let dy := pi.2 - pj.2
          let s2 := dx * dx + dy * dy
          let idx := pqIdx ((s2 * (radDen : Int)) / d2) 0
          let ok := stJ.1 && decide (0 < s2) && (s2 * (radDen : Int)) % d2 == 0 && decide (0 ≤ idx)
          let pn := if 0 ≤ idx then addLanePN stJ.2 idx.toNat (-(lam * bi * bj)) else stJ.2
          (ok, pn)) stI) (okLen, st0.2.2)
      foldG2dPN rest (res.1, s1, res.2)

def foldT7PN : List (Nat × Nat × Nat × Int × List Int) → Bool × Int × Nat × Nat → Bool × Int × Nat × Nat
  | [], st => st
  | (r1, r2, den, lam, bv) :: rest, st0 =>
      let okLen := st0.1 && decide (0 < den ∧ 0 ≤ lam ∧ lam < 1 <<< 44 ∧ bv.length == 7 ∧ r1 ≤ 5 * den ∧ r2 ≤ 5 * den) &&
        bv.all (fun b => b == -1 || b == 1)
      let s1 := bv.foldl (fun s b => if b == -1 then s - lam else s) st0.2.1
      let d2 : Int := (den : Int) * (den : Int)
      let res := (List.range 7).foldl (fun stI i =>
        let bi := bv.getD i 0
        (List.range (7 - (i + 1))).foldl (fun stJ d =>
          let j := i + 1 + d
          let bj := bv.getD j 0
          let s2 := tri7SqNum r1 r2 i j
          let idx := pqIdx ((s2 * (radDen : Int)) / d2) 0
          let ok := stJ.1 && decide (0 < s2) && (s2 * (radDen : Int)) % d2 == 0 && decide (0 ≤ idx)
          let pn := if 0 ≤ idx then addLanePN stJ.2 idx.toNat (-(lam * bi * bj)) else stJ.2
          (ok, pn)) stI) (okLen, st0.2.2)
      foldT7PN rest (res.1, s1, res.2)

def listToPN : List Int → Nat → Nat × Nat → Nat × Nat
  | [], _, pn => pn
  | v :: r, i, pn => listToPN r (i + 1) (addLanePN pn i v)

def checkPairsAndHmOk : Bool :=
  let r0 := foldProbePN coordsP0 pairsP0
  let r1 := foldProbePN coordsP1 pairsP1
  let r2 := foldProbePN coordsP2 pairsP2
  let rg := foldG2dPN auxGrid2d (true, 0, 0, 0)
  let rt := foldT7PN auxTri7 (true, 0, 0, 0)
  let rc := listToPN cInInt 0 (0, 0)
  let sTot := singP0.foldl (· + ·) 0 + singP1.foldl (· + ·) 0 + singP2.foldl (· + ·) 0 + rg.2.1 + rt.2.1
  let pTot := r0.2.1 + r1.2.1 + r2.2.1 + rg.2.2.1 + rt.2.2.1 + rc.2
  let nTot := r0.2.2 + r1.2.2 + r2.2.2 + rg.2.2.2 + rt.2.2.2 + rc.1
  let okLt := allLanesLtMask12 top4Mask12 pTot && allLanesLtMask12 top4Mask12 nTot &&
              allLanesLtMask12 top16Mask12 r0.2.1 && allLanesLtMask12 top16Mask12 r0.2.2 &&
              allLanesLtMask12 top16Mask12 r1.2.1 && allLanesLtMask12 top16Mask12 r1.2.2 &&
              allLanesLtMask12 top16Mask12 r2.2.1 && allLanesLtMask12 top16Mask12 r2.2.2 &&
              allLanesLtMask12 top16Mask12 rg.2.2.1 && allLanesLtMask12 top16Mask12 rg.2.2.2 &&
              allLanesLtMask12 top16Mask12 rt.2.2.1 && allLanesLtMask12 top16Mask12 rt.2.2.2 &&
              allLanesLtMask12 top16Mask12 rc.1 && allLanesLtMask12 top16Mask12 rc.2
  r0.1 && r1.1 && r2.1 && rg.1 && rt.1 &&
  decide (sTot = kTotalInt ∧ vInt.sum = kTotalInt ∧ pairClassesPQ.length = 108 ∧ cInInt.length = 108 ∧
          pairsP0.length < 4096 ∧ pairsP1.length < 4096 ∧ pairsP2.length < 4096 ∧
          auxGrid2d.length < 64 ∧ auxTri7.length < 64) &&
  (cInInt.all fun v => decide (v.natAbs < 1 <<< 44)) &&
  okLt && (pTot == nTot)

def isUnitTriVerts (cs : List (Int × Int × Int × Int)) (vs : List Nat) : Bool :=
  match vs with
  | [a, b, c] =>
      decide (a < cs.length ∧ b < cs.length ∧ c < cs.length) &&
      dist2V2Pure (cs.getD a (0,0,0,0)) (cs.getD b (0,0,0,0)) == (1296, 0) &&
      dist2V2Pure (cs.getD b (0,0,0,0)) (cs.getD c (0,0,0,0)) == (1296, 0) &&
      dist2V2Pure (cs.getD a (0,0,0,0)) (cs.getD c (0,0,0,0)) == (1296, 0)
  | _ => false

def lMaskToVerts (off nL : Nat) (lOrd : List Nat) (lm : Nat) : List Nat :=
  (bitsOfMask nL lm 0 []).map fun p => off + lOrd.getD p 0

/-- Full structural, geometric, symmetry, and triangle-mask checks on a single probe (`n ≤ 44`, `n*n < 4096`). -/
def checkProbeGeomOk (cs : List (Int × Int × Int × Int)) (nC nL kB : Nat)
    (symC lOrd : List Nat) (trisC : List Nat)
    (c2l1 c1l2 : List (Nat × Nat)) (l3 : List Nat) (lrTris : List (Nat × Nat × Nat))
    (sing : List Int) (pairs : List (Nat × Nat × Int))
    (spC spCL : List (Nat × List (Nat × Nat))) : Bool :=
  let n := nC + nL + nL
  let sym := fun v => applySym nC nL symC v
  let normPairsPN (f : Nat → Nat) : Nat × Nat :=
    pairs.foldl (fun pn (i, j, w) =>
      if w == 0 then pn
      else
        let a := f i; let b := f j
        let u := if a ≤ b then a else b
        let v := if a ≤ b then b else a
        addLanePN pn (u * n + v) w) (0, 0)
  let np1 := normPairsPN id
  let np2 := normPairsPN sym
  let spCExp : List (Nat × Nat × Nat) :=
    let sL := (List.range nC).foldl (fun acc i =>
      let w := sing.getD i 0; if w == 0 then acc else
        let k := 1 <<< i; let pn := addLanePN (0, 0) (k &&& 4095) w
        (k >>> 12, pn.1, pn.2) :: acc) []
    let pL := pairs.foldl (fun acc (i, j, w) =>
      if w != 0 && i < nC && j < nC then
        let k := (1 <<< i) ||| (1 <<< j); let pn := addLanePN (0, 0) (k &&& 4095) w
        (k >>> 12, pn.1, pn.2) :: acc
      else acc) sL
    pL.map (fun e => [e]) |> mergeAllWM
  let spCLExp : List (Nat × Nat × Nat) :=
    let sL := (List.range nL).foldl (fun acc j =>
      let w := sing.getD (nC + j) 0; if w == 0 then acc else
        let k := 1 <<< findIdx lOrd j; let pn := addLanePN (0, 0) (k &&& 4095) w
        (k >>> 12, pn.1, pn.2) :: acc) []
    let pL := pairs.foldl (fun acc (i, j, w) =>
      if w == 0 then acc
      else if nC ≤ i && i < nC + nL && nC ≤ j && j < nC + nL then
        let k := (1 <<< findIdx lOrd (i - nC)) ||| (1 <<< findIdx lOrd (j - nC))
        let pn := addLanePN (0, 0) (k &&& 4095) w
        (k >>> 12, pn.1, pn.2) :: acc
      else if i < nC && nC ≤ j && j < nC + nL then
        let k := (1 <<< (i + nL)) ||| (1 <<< findIdx lOrd (j - nC))
        let pn := addLanePN (0, 0) (k &&& 4095) w
        (k >>> 12, pn.1, pn.2) :: acc
      else if nC ≤ i && i < nC + nL && j < nC then
        let k := (1 <<< (j + nL)) ||| (1 <<< findIdx lOrd (i - nC))
        let pn := addLanePN (0, 0) (k &&& 4095) w
        (k >>> 12, pn.1, pn.2) :: acc
      else acc) sL
    pL.map (fun e => [e]) |> mergeAllWM
  let spCUnp := unpackWMSparseNeg spC
  let spCLUnp := unpackWMSparseNeg spCL
  let spOk :=
    decide (pairs.length < 4096 ∧ spC.length < 4096 ∧ spCL.length < 4096) &&
    (sing.all fun w => decide (w.natAbs < 1 <<< 44)) &&
    (pairs.all fun p => decide (p.2.2.natAbs < 1 <<< 44)) &&
    allLanesLtMask12 top16Mask12 np1.1 && allLanesLtMask12 top16Mask12 np1.2 &&
    allLanesLtMask12 top16Mask12 np2.1 && allLanesLtMask12 top16Mask12 np2.2 &&
    (spCUnp.all fun e => allLanesLtMask12 top16Mask12 e.2.1 && allLanesLtMask12 top16Mask12 e.2.2) &&
    (spCLUnp.all fun e => allLanesLtMask12 top16Mask12 e.2.1 && allLanesLtMask12 top16Mask12 e.2.2)
  spOk &&
  decide (cs.length = n ∧ symC.length = nC ∧ lOrd.length = nL ∧ sing.length = n ∧ n * n < 4096) &&
  (cs.all fun c => let pq := dist2V2Pure c (0,0,0,0); decide (pq.1 + 6 * |pq.2| ≤ 32400)) &&
  ((List.range nC).all fun i => decide (symC.getD i 0 < nC ∧ symC.getD (symC.getD i 0) 0 = i)) &&
  ((List.range nL).all fun j => decide (lOrd.getD j 0 < nL) && (lOrd.elem j)) &&
  ((List.range n).all fun i => (List.range n).all fun j =>
    dist2V2Pure (cs.getD i (0,0,0,0)) (cs.getD j (0,0,0,0)) ==
    dist2V2Pure (cs.getD (sym i) (0,0,0,0)) (cs.getD (sym j) (0,0,0,0))) &&
  ((List.range n).all fun i => sing.getD (sym i) 0 == sing.getD i 0) &&
  (pairs.all fun (i, j, w) =>
    w == 0 || (decide (i ≠ j ∧ i < n ∧ j < n) &&
      !((nC ≤ i && i < nC + nL && nC + nL ≤ j) || (nC + nL ≤ i && nC ≤ j && j < nC + nL)))) &&
  allLanesLtMask12 top4Mask12 (np1.1 + np2.2) && (np1.1 + np2.2 == np1.2 + np2.1) &&
  checkWMZero (mergeAllWM [spCExp, spCUnp]) &&
  checkWMZero (mergeAllWM [spCLExp, spCLUnp]) &&
  (trisC.all fun cm => decide (cm < 1 <<< nC) && isUnitTriVerts cs (bitsOfMask nC cm 0 [])) &&
  (c2l1.all fun (cm, lm) => decide (cm < 1 <<< nC ∧ lm < 1 <<< nL) &&
    isUnitTriVerts cs (bitsOfMask nC cm 0 [] ++ lMaskToVerts nC nL lOrd lm)) &&
  (c1l2.all fun (cm, lm) => decide (cm < 1 <<< nC ∧ lm < 1 <<< nL) &&
    isUnitTriVerts cs (bitsOfMask nC cm 0 [] ++ lMaskToVerts nC nL lOrd lm)) &&
  (l3.all fun lm => decide (lm < 1 <<< nL) &&
    isUnitTriVerts cs (lMaskToVerts nC nL lOrd lm)) &&
  (lrTris.all fun (cm, lm, rm) =>
    decide (cm < 1 <<< nC ∧ lm < 1 <<< kB ∧ rm < 1 <<< kB) &&
    isUnitTriVerts cs (bitsOfMask nC cm 0 [] ++ lMaskToVerts nC nL lOrd lm ++ lMaskToVerts (nC + nL) nL lOrd rm))

theorem pairsAndHmOk : checkPairsAndHmOk = true := by decide +kernel

theorem probeGeomP0Ok :
    checkProbeGeomOk coordsP0 14 12 9 symCP0 lOrderP0 trisCP0 c2l1P0 c1l2P0 l3P0 lrTrisP0 singP0 pairsP0 spWMC_P0 spWMCL_P0 = true := by
  decide +kernel

theorem probeGeomP1Ok :
    checkProbeGeomOk coordsP1 10 15 6 symCP1 lOrderP1 trisCP1 c2l1P1 c1l2P1 l3P1 lrTrisP1 singP1 pairsP1 spWMC_P1 spWMCL_P1 = true := by
  decide +kernel

theorem probeGeomP2Ok :
    checkProbeGeomOk coordsP2 5 17 11 symCP2 lOrderP2 trisCP2 c2l1P2 c1l2P2 l3P2 lrTrisP2 singP2 pairsP2 spWMC_P2 spWMCL_P2 = true := by
  decide +kernel

end C100a
