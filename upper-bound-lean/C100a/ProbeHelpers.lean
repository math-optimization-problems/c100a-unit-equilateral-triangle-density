module

public import C100a.ProbeCoords

/-!
# Shared Pure-`Init` Shard Checkers for `C_100a v2.1`
-/

@[expose] public section

namespace C100a

def mapBitPerm : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | s :: r, m, acc => mapBitPerm r (m >>> 1) (if (m &&& 1) == 1 then acc ||| (1 <<< s) else acc)

def symMcOf (symC : List Nat) (mc : Nat) : Nat := mapBitPerm symC mc 0

def forbC2Of (c2l1 : List (Nat × Nat)) (mc : Nat) : Nat :=
  c2l1.foldl (fun acc p => if (p.1 &&& mc) == p.1 then acc ||| p.2 else acc) 0

def actLMaskOf (symC : List Nat) (c2l1 : List (Nat × Nat)) (lrTris : List (Nat × Nat × Nat)) (mc : Nat) : Nat :=
  let fL := forbC2Of c2l1 mc
  let fR := forbC2Of c2l1 (symMcOf symC mc)
  lrTris.foldl (fun acc t =>
    if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then acc ||| t.2.1 else acc) 0

def findIdxAux : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | x :: r, v, i => if x == v then i else findIdxAux r v (i + 1)

def findIdx (xs : List Nat) (v : Nat) : Nat := findIdxAux xs v 0

def bitsOfMask : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | k + 1, m, b, acc => bitsOfMask k (m >>> 1) (b + 1) (if (m &&& 1) == 1 then b :: acc else acc)

/-- Check one transfer's congruence (`u0 ≅ v0`), nodup, bounds, `k ≤ 12`, non-`LR`-mixing,
and that every lane of `tPos, tNeg` is `< 2^32` and within `2^k` lanes. -/
def checkOneTrW (tr : Nat × Nat × List Nat × List Nat × Nat × Nat) : Bool :=
  let pa := tr.1; let pb := tr.2.1
  let u0 := tr.2.2.1; let v0 := tr.2.2.2.1
  let tPos := tr.2.2.2.2.1; let tNeg := tr.2.2.2.2.2
  let ca := probeCoords pa; let cb := probeCoords pb
  let na := ca.length; let nb := cb.length
  let k := u0.length
  let chkWing (p : Nat) (u : List Nat) : Bool :=
    let nC := probeNC p; let nL := probeNL p
    !(u.any (fun i => decide (nC ≤ i ∧ i < nC + nL)) && u.any (fun i => decide (nC + nL ≤ i)))
  decide (pa < 3 ∧ pb < 3 ∧ k ≤ 12) &&
  isNodupNat u0 && isNodupNat v0 &&
  u0.all (fun i => decide (i < na)) && v0.all (fun i => decide (i < nb)) &&
  checkPairListCong (u0.map fun i => ca.getD i (0, 0, 0, 0)) (v0.map fun i => cb.getD i (0, 0, 0, 0)) &&
  chkWing pa u0 && chkWing pb v0 &&
  decide (tPos < 1 <<< (64 <<< k) ∧ tNeg < 1 <<< (64 <<< k)) &&
  ((tPos &&& top32Mask12) == 0) && ((tNeg &&& top32Mask12) == 0)

def trSideWM (tp sideP : Nat) (u0 : List Nat) (posSgn : Bool) (tPos tNeg : Nat) :
    List (List (Nat × Nat × Nat)) × List (List (Nat × Nat × Nat)) :=
  if sideP != tp then ([], [])
  else
    let nC := probeNC tp; let nL := probeNL tp
    let symC := probeSymC tp; let lOrd := probeLOrder tp
    let pW := if posSgn then tPos else tNeg
    let nW := if posSgn then tNeg else tPos
    let hasL := u0.any (fun v => decide (nC ≤ v ∧ v < nC + nL))
    let hasR := u0.any (fun v => decide (nC + nL ≤ v))
    let u1 := u0.map (applySym nC nL symC)
    if !hasL && !hasR then
      ([sideToWM u0 pW nW, sideToWM u1 pW nW], [])
    else
      let tup := if hasL then u0 else u1
      let tgt := tup.map (fun v => if v < nC then v + nL else findIdx lOrd (v - nC))
      ([], [sideToWM tgt pW nW])

/-- Verify a batch of transfers aggregates exactly to `(expC, expCL)` for target probe `tp`. -/
def checkAggShard (tp : Nat) (trs : List (Nat × Nat × List Nat × List Nat × Nat × Nat))
    (expC expCL : List (Nat × List (Nat × Nat))) : Bool :=
  let res := trs.foldl (fun (st : List (List (Nat × Nat × Nat)) × List (List (Nat × Nat × Nat))) tr =>
    let pa := tr.1; let pb := tr.2.1
    if pa != tp && pb != tp then st
    else
      let u0 := tr.2.2.1; let v0 := tr.2.2.2.1
      let tP := tr.2.2.2.2.1; let tN := tr.2.2.2.2.2
      let s1 := trSideWM tp pa u0 true tP tN
      let s2 := trSideWM tp pb v0 false tP tN
      (s1.1 ++ s2.1 ++ st.1, s1.2 ++ s2.2 ++ st.2)) ([], [])
  let ec := unpackWMSparseNeg expC
  let ecl := unpackWMSparseNeg expCL
  let okE := ec.all (fun e => allLanesLtMask12 top16Mask12 e.2.1 && allLanesLtMask12 top16Mask12 e.2.2) &&
             ecl.all (fun e => allLanesLtMask12 top16Mask12 e.2.1 && allLanesLtMask12 top16Mask12 e.2.2)
  okE && checkWMZero (mergeAllWM (ec :: res.1)) && checkWMZero (mergeAllWM (ecl :: res.2))

/-! ## 4096-Lane SWAR Leaf Checker (`checkSwarShard12`) -/

def forbWordFromPre (pre : List (Nat × Nat)) (mlHi : Nat) : Nat :=
  pre.foldl (fun acc p =>
    if (p.1 &&& mlHi) == p.1 then
      if p.2 == hMask12 then hMask12 else acc ||| p.2
    else acc) 0

def checkLeafTree (pre : List (Nat × Nat)) (cap12 : Nat) :
    (dL : Nat) → Nat → HTree dL (Nat × Nat) → Bool
  | 0, curHi, (pos, neg) =>
      let forb := forbWordFromPre pre curHi
      if forb == hMask12 then true
      else
        allLanesLtMask12 top16Mask12 pos && allLanesLtMask12 top16Mask12 neg &&
        let pS := sos12W pos
        let nS := sos12W neg
        swarCheckVecFast hMask12 (pS + cbVec12) forb (hMask12 + nS + cap12)
  | dL + 1, curHi, (t0, t1) =>
      checkLeafTree pre cap12 dL (curHi * 2) t0 &&
      checkLeafTree pre cap12 dL (curHi * 2 + 1) t1

/-- Nested `HTree dC (HTree dL (Nat × Nat))` (outer `dC` = `tcLo`, inner `dL` = `tlHi`, `dC + dL ≤ 9`). -/
def sliceAddL (dL : Nat) (a b : HTree dL (Nat × Nat)) : HTree dL (Nat × Nat) := htAdd dL a b

def buildHTree2 (dC dL : Nat) (lo : Nat) (xs : List (Nat × Nat × Nat)) :
    HTree dC (HTree dL (Nat × Nat)) :=
  match dC with
  | 0 => buildHTree dL lo xs
  | dC' + 1 =>
      match xs with
      | [] => htZero (dC' + 1) (htZero dL (0, 0))
      | _ =>
          let mid := lo + (1 <<< (dC' + dL))
          let sp := splitWMAt mid xs
          (buildHTree2 dC' dL lo sp.1, buildHTree2 dC' dL mid sp.2)

def ht2Add (dL : Nat) : (dC : Nat) → HTree dC (HTree dL (Nat × Nat)) → HTree dC (HTree dL (Nat × Nat)) → HTree dC (HTree dL (Nat × Nat))
  | 0, a, b => htAdd dL a b
  | dC + 1, (a0, a1), (b0, b1) => (ht2Add dL dC a0 b0, ht2Add dL dC a1 b1)

def checkCSos2 (dL : Nat) (cTris : List Nat) (chkLeaf : Nat → HTree dL (Nat × Nat) → Bool) :
    (dC : Nat) → Nat → HTree dC (HTree dL (Nat × Nat)) → Bool
  | 0, curMc, t =>
      if noTri cTris curMc then chkLeaf curMc (htSosMSB dL t) else true
  | dC + 1, curMc, (t0, t1) =>
      if !checkCSos2 dL cTris chkLeaf dC (curMc * 2) t0 then false
      else
        let mc1 := curMc * 2 + 1
        if noTri cTris (mc1 <<< dC) then
          checkCSos2 dL cTris chkLeaf dC mc1 (ht2Add dL dC t0 t1)
        else true

/-- Precompute `(hiMask, patHigh12)` pairs for active `c2l1`, `c1l2`, `l3` triangles at `mc`. -/
def preForbPats12 (c2l1 c1l2 : List (Nat × Nat)) (l3Pre : List (Nat × Nat)) (mc : Nat) : List (Nat × Nat) :=
  let a := c2l1.foldl (fun acc p =>
    if (p.1 &&& mc) == p.1 then (p.2 >>> 12, patHighW bh12List hMask12 (p.2 &&& 4095)) :: acc else acc) l3Pre
  c1l2.foldl (fun acc p =>
    if (p.1 &&& mc) == p.1 then (p.2 >>> 12, patHighW bh12List hMask12 (p.2 &&& 4095)) :: acc else acc) a

def checkSwarShard12 (dC dL pfx kB : Nat) (cTris : List Nat)
    (c2l1 c1l2 : List (Nat × Nat)) (l3 : List Nat)
    (mCL : List (Nat × List (Nat × Nat))) (capFn : Nat → Nat × Nat) : Bool :=
  let unp := unpackWMSparse mCL
  let okIn := unp.all fun e => allLanesLtMask12 top20Mask12 e.2.1 && allLanesLtMask12 top20Mask12 e.2.2
  let filt := filterMergePfx (dC + dL) pfx unp
  let tree := buildHTree2 dC dL 0 filt
  let l3Pre := l3.map fun lm => (lm >>> 12, patHighW bh12List hMask12 (lm &&& 4095))
  let chkLeaf (mc : Nat) (sub : HTree dL (Nat × Nat)) : Bool :=
    let cp := capFn mc
    let kt := cp.1; let raw := cp.2
    if !(decide (kt ≤ kB) && allLanesLt62N (64 <<< kt) (ttbMaskOf kt) raw) then false
    else
      let cap12 := dupPow2 (64 <<< kt) (12 - kt) raw
      let pre := preForbPats12 c2l1 c1l2 l3Pre mc
      checkLeafTree pre cap12 dL 0 sub
  okIn && checkCSos2 dL cTris chkLeaf dC pfx tree

/-! ## Multi-Lane SWAR Active Bridge Checker (`checkBridgeShard`) -/

def evalMCFromSos (scList : List (Nat × Nat × Nat)) (mc : Nat) : Int :=
  let hi := mc >>> 12; let lo := mc &&& 4095
  scList.foldl (fun s e =>
    if (e.1 &&& hi) == e.1 then s + Int.ofNat (laneGet e.2.1 lo) - Int.ofNat (laneGet e.2.2 lo)
    else s) 0

def checkInvarBits (aL capW : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (b, lmB) :: r =>
      (if Nat.testBit aL b then true
       else
         let lo := capW &&& lmB
         capW == lo + (lo <<< (64 <<< b))) &&
      checkInvarBits aL capW r

def checkBridgeBits (aL capL capR hM rM : Nat) (budget : Int) (actPats : List (Nat × Nat)) :
    Nat → Nat → Bool
  | 0, bl =>
      let capLb := laneGet capL bl
      let rem : Int := budget + Int.ofNat capBiasVal + Int.ofNat capBiasVal - Int.ofNat capLb
      if rem < 0 || rem ≥ Int.ofNat laneHalf then false
      else
        let forbR := actPats.foldl (fun acc t => if (t.1 &&& bl) == t.1 then acc ||| t.2 else acc) 0
        if forbR == hM then true
        else
          let lv := (laneHalf + rem.toNat) * rM
          swarCheckVecFast hM capR forbR lv
  | b + 1, bl =>
      checkBridgeBits aL capL capR hM rM budget actPats b bl &&
      (if Nat.testBit aL b then
         checkBridgeBits aL capL capR hM rM budget actPats b (bl ||| (1 <<< b))
       else true)

def checkBridgeRange (cTris : List Nat) (chkOne : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | mc, cnt + 1 =>
      (if noTri cTris mc then chkOne mc else true) && checkBridgeRange cTris chkOne (mc + 1) cnt

def checkBridgeShard (kB hM rM ttbM : Nat) (bhL : List Nat)
    (cTris symC : List Nat) (c2l1 : List (Nat × Nat)) (lrTris : List (Nat × Nat × Nat))
    (Bp : Int) (mC : List (Nat × List (Nat × Nat))) (capFn : Nat → Nat × Nat)
    (lo cnt : Nat) : Bool :=
  let mcUnp := unpackWMSparse mC
  let okMC := mcUnp.all fun e => allLanesLtMask12 top16Mask12 e.2.1 && allLanesLtMask12 top16Mask12 e.2.2
  let scList := mcUnp.map fun e => (e.1, sos12W e.2.1, sos12W e.2.2)
  let lmPairs := (List.range kB).map fun b => (b, lowMaskPow2 kB b)
  let chkOne (mc : Nat) : Bool :=
    let smc := symMcOf symC mc
    let fL := forbC2Of c2l1 mc
    let fR := forbC2Of c2l1 smc
    let aL := lrTris.foldl (fun acc t =>
      if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then acc ||| t.2.1 else acc) 0
    let aR := lrTris.foldl (fun acc t =>
      if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then acc ||| t.2.2 else acc) 0
    let cpL := capFn mc; let cpR := capFn smc
    if !(decide (cpL.1 ≤ kB ∧ cpR.1 ≤ kB) &&
         allLanesLt62N (64 <<< cpL.1) (ttbMaskOf cpL.1) cpL.2 &&
         allLanesLt62N (64 <<< cpR.1) (ttbMaskOf cpR.1) cpR.2) then false
    else
      let capL := dupPow2 (64 <<< cpL.1) (kB - cpL.1) cpL.2
      let capR := dupPow2 (64 <<< cpR.1) (kB - cpR.1) cpR.2
      if !(allLanesLt62N (64 <<< kB) ttbM capL && allLanesLt62N (64 <<< kB) ttbM capR &&
           checkInvarBits aL capL lmPairs) then false
      else
        let _ := aR
        let actPats := lrTris.foldl (fun acc t =>
          if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then
            (t.2.1, patHighW bhL hM t.2.2) :: acc
          else acc) []
        let budget := Bp - evalMCFromSos scList mc
        checkBridgeBits aL capL capR hM rM budget actPats kB 0
  okMC && checkBridgeRange cTris chkOne lo cnt

end C100a
