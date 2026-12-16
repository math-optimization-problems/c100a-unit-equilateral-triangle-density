module

public import C100a.SwarCore

/-!
# Pure-`Init` Runtime Kernels for `C_100a v2.1` (4096-Lane SWAR + Delta-Swap + Sparse WM)

Zero Mathlib imports, zero custom `inductive` types (nested `Prod` `Hyper d` with `d ≤ 9` only).
All soundness proofs live in `C100a.SwarCoreSound` and `C100a.SwarProbeSound`.
-/

@[expose] public section

namespace C100a

/-- Exact signed pairwise squared distance in `ℚ(√33) / 1296` for `(a + b√33, (c + d√33)√3) / 36`. -/
def dist2V2Pure (c1 c2 : Int × Int × Int × Int) : Int × Int :=
  let a := c1.1 - c2.1
  let b := c1.2.1 - c2.2.1
  let c := c1.2.2.1 - c2.2.2.1
  let d := c1.2.2.2 - c2.2.2.2
  (a * a + 33 * b * b + 3 * c * c + 99 * d * d, 2 * (a * b + 3 * c * d))

def checkPairListCong (pu pv : List (Int × Int × Int × Int)) : Bool :=
  let rec go : List (Int × Int × Int × Int) → List (Int × Int × Int × Int) → Bool
    | [], [] => true
    | x :: xs, y :: ys =>
        let rec row : List (Int × Int × Int × Int) → List (Int × Int × Int × Int) → Bool
          | [], [] => true
          | x' :: xs', y' :: ys' => dist2V2Pure x x' == dist2V2Pure y y' && row xs' ys'
          | _, _ => false
        row xs ys && go xs ys
    | _, _ => false
  go pu pv

/-- Legacy 64-bit `(key28, val36+2^35)` unpacker (used for compact `pairsP0..2` in `ProbeCoords`). -/
def coeffBias : Int := 34359738368
def coeffShift : Nat := 28
def keyMask28 : Nat := 268435455
def entryMask64 : Nat := 18446744073709551615

def unpack64Aux : Nat → Nat → List (Nat × Int) → List (Nat × Int)
  | 0, _, acc => acc
  | n + 1, w, acc =>
      let e := w &&& entryMask64
      let k := e &&& keyMask28
      let v : Int := Int.ofNat (e >>> coeffShift) - coeffBias
      unpack64Aux n (w >>> 64) ((k, v) :: acc)

def unpackBlocks (blocks : List (Nat × Nat)) : List (Nat × Int) :=
  blocks.foldl (fun acc p => unpack64Aux p.1 p.2 acc) []

def isSub (t m : Nat) : Bool := (t &&& m) == t

def noTri (tris : List Nat) (m : Nat) : Bool :=
  tris.all fun t => !isSub t m

/-! ## Word-Map (`WM = List (Nat × Nat × Nat)` of `(hi, pos4096, neg4096)`) -/

def valMask48 : Nat := 281474976710655

/-- Unpack `cnt` 64-bit `(lo12 | (|v| << 12) | (neg << 60))` entries directly into `(pos4096, neg4096)`. -/
def unpackLoChunk : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, p, n => (p, n)
  | k + 1, w, p, n =>
      let e := w &&& entryMask64
      let sh := 64 * (e &&& 4095)
      let u := (e >>> 12) &&& valMask48
      if (e >>> 60) == 0 then unpackLoChunk k (w >>> 64) (p + (u <<< sh)) n
      else unpackLoChunk k (w >>> 64) p (n + (u <<< sh))

def unpackLoBlocks : List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], p, n => (p, n)
  | (cnt, w) :: r, p, n =>
      let pn := unpackLoChunk cnt w p n
      unpackLoBlocks r pn.1 pn.2

def unpackWMSparse : List (Nat × List (Nat × Nat)) → List (Nat × Nat × Nat)
  | [] => []
  | (hi, blks) :: r =>
      let pn := unpackLoBlocks blks 0 0
      (hi, pn.1, pn.2) :: unpackWMSparse r

def unpackWMSparseNeg : List (Nat × List (Nat × Nat)) → List (Nat × Nat × Nat)
  | [] => []
  | (hi, blks) :: r =>
      let pn := unpackLoBlocks blks 0 0
      (hi, pn.2, pn.1) :: unpackWMSparseNeg r

/-- Structurally recursive merge of two `WM` lists (sum-preserving for ALL inputs & ALL fuel). -/
def mergeWMAux : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, (k1, p1, n1) :: xs, (k2, p2, n2) :: ys =>
      if k1 == k2 then (k1, p1 + p2, n1 + n2) :: mergeWMAux f xs ys
      else if k1 < k2 then (k1, p1, n1) :: mergeWMAux f xs ((k2, p2, n2) :: ys)
      else (k2, p2, n2) :: mergeWMAux f ((k1, p1, n1) :: xs) ys

def mergeWM (xs ys : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  mergeWMAux 16384 xs ys

def mergePairsWM : List (List (Nat × Nat × Nat)) → List (List (Nat × Nat × Nat))
  | [] => []
  | [a] => [a]
  | a :: b :: r => mergeWM a b :: mergePairsWM r

def mergeAllWMAux : Nat → List (List (Nat × Nat × Nat)) → List (Nat × Nat × Nat)
  | _, [] => []
  | _, [a] => a
  | 0, a :: r => r.foldl mergeWM a
  | f + 1, ls => mergeAllWMAux f (mergePairsWM ls)

def mergeAllWM (ls : List (List (Nat × Nat × Nat))) : List (Nat × Nat × Nat) :=
  mergeAllWMAux 10 ls

def checkWMZero : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (_, p, n) :: r => p == n && allLanesLtMask12 top4Mask12 p && checkWMZero r

/-- Verify `∑ srcs = tgt` across all `(hi, lo12)` keys (and check no lane exceeds `2^60`). -/
def checkWMSum (srcs : List (List (Nat × List (Nat × Nat)))) (tgt : List (Nat × List (Nat × Nat))) : Bool :=
  let sUnps := srcs.map unpackWMSparse
  let allOkSrc := sUnps.all fun s => s.all fun e =>
    allLanesLtMask12 top16Mask12 e.2.1 && allLanesLtMask12 top16Mask12 e.2.2
  let tUnp := unpackWMSparseNeg tgt
  let allOkTgt := tUnp.all fun e =>
    allLanesLtMask12 top16Mask12 e.2.1 && allLanesLtMask12 top16Mask12 e.2.2
  allOkSrc && allOkTgt && checkWMZero (mergeAllWM (tUnp :: sUnps))

/-! ## Knuth Delta-Swap Bit Permutation & Transfer Slicing -/

def applyResolvedSwaps : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (m10, d) :: r, x => applyResolvedSwaps r (dswapW m10 d x)

def resolveSwaps12 : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (i, j) :: r => dswapPair12 i j :: resolveSwaps12 r

def listSwap (xs : List Nat) (i j : Nat) : List Nat :=
  let vi := xs.getD i 0
  let vj := xs.getD j 0
  (xs.set i vj).set j vi

def minIdxFrom : List Nat → Nat → Nat → Nat → Nat
  | [], _, bestI, _ => bestI
  | x :: r, curI, bestI, bestV =>
      if x < bestV then minIdxFrom r (curI + 1) curI x
      else minIdxFrom r (curI + 1) bestI bestV

def selSortAux : Nat → List Nat → List (Nat × Nat) → List Nat × List (Nat × Nat)
  | 0, xs, acc => (xs, acc.reverse)
  | rem + 1, xs, acc =>
      let i := xs.length - (rem + 1)
      let j := minIdxFrom (xs.drop i) i i (xs.getD i 0)
      if i < j then selSortAux rem (listSwap xs i j) ((i, j) :: acc)
      else selSortAux rem xs acc

/-- Sort `xs` (`length ≤ 12`) ascending and return `(sorted, swaps)` with `i < j < xs.length`. -/
def selSortSwaps (xs : List Nat) : List Nat × List (Nat × Nat) :=
  selSortAux xs.length xs []

/-- Given strictly ascending `loTgts` (`p_0 < ... < p_{b-1} < 12`), build swaps `(r, p_r)` (`r < p_r`)
in descending `r` order sending bit `r` to `p_r` (with `b..11` empty/zero). -/
def scatterSwapsAux : List Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => acc
  | p :: rest, r, acc =>
      scatterSwapsAux rest (r + 1) (if r < p then (r, p) :: acc else acc)

def scatterSwaps (loTgts : List Nat) : List (Nat × Nat) :=
  scatterSwapsAux loTgts 0 []

def isStrictlyAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => decide (a < b) && isStrictlyAsc (b :: r)

def isNodupNat : List Nat → Bool
  | [] => true
  | x :: r => !r.elem x && isNodupNat r

/-- Split `(p, n)` (`2^(b+a)` lanes) along `hiRev` (descending high bit positions `≥ 0`),
emitting strictly ascending `(hi, scatter p, scatter n)` and pruning empty `(0, 0)` subtrees. -/
def sliceHiRec (shB : Nat) (sw2P : List (Nat × Nat)) :
    List Nat → Nat → Nat → Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [], curHi, p, n, acc =>
      if p == 0 && n == 0 then acc
      else (curHi, applyResolvedSwaps sw2P p, applyResolvedSwaps sw2P n) :: acc
  | h :: rest, curHi, p, n, acc =>
      if p == 0 && n == 0 then acc
      else
        let half := shB >>> 1
        let mask := (1 <<< half) - 1
        let acc1 := sliceHiRec half sw2P rest (curHi ||| (1 <<< h)) (p >>> half) (n >>> half) acc
        sliceHiRec half sw2P rest curHi (p &&& mask) (n &&& mask) acc1

/-- Convert a single transfer side `(tgtBits, tPos, tNeg)` (`tgtBits.length ≤ 12`) to a sorted `WM`. -/
def sideToWM (tgtBits : List Nat) (tPos tNeg : Nat) : List (Nat × Nat × Nat) :=
  let k := tgtBits.length
  let sr := selSortSwaps tgtBits
  let sorted := sr.1
  let sw1P := resolveSwaps12 sr.2
  let p1 := applyResolvedSwaps sw1P tPos
  let n1 := applyResolvedSwaps sw1P tNeg
  let loTgts := sorted.filter (· < 12)
  let hiTgts := (sorted.filter (· ≥ 12)).map (· - 12)
  let sw2P := resolveSwaps12 (scatterSwaps loTgts)
  sliceHiRec (64 <<< k) sw2P hiTgts.reverse 0 p1 n1 []

/-! ## Compact Binary Tree `BTree d` (`d ≤ 9`, nested `Prod` of `(Nat × Nat)` leaves) -/

abbrev HTree : Nat → Type → Type
  | 0, α => α
  | d + 1, α => HTree d α × HTree d α

def htZero : (d : Nat) → α → HTree d α
  | 0, z => z
  | d + 1, z => let w := htZero d z; (w, w)

def htAdd : (d : Nat) → HTree d (Nat × Nat) → HTree d (Nat × Nat) → HTree d (Nat × Nat)
  | 0, a, b => (a.1 + b.1, a.2 + b.2)
  | d + 1, (a0, a1), (b0, b1) => (htAdd d a0 b0, htAdd d a1 b1)

/-- MSB-first Yates SOS over `HTree d (Nat × Nat)` (left = bit 0, right = bit 1). -/
def htSosMSB : (d : Nat) → HTree d (Nat × Nat) → HTree d (Nat × Nat)
  | 0, a => a
  | d + 1, (h0, h1) =>
      let s0 := htSosMSB d h0
      let s1 := htSosMSB d h1
      (s0, htAdd d s0 s1)

/-- Split a sorted `WM` list at `mid` (`k < mid` vs `k ≥ mid`) in one pass. -/
def splitWMAt (mid : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (k, p, n) :: r =>
      if k < mid then
        let sp := splitWMAt mid r
        ((k, p, n) :: sp.1, sp.2)
      else ([], (k, p, n) :: r)

/-- Build an MSB-first `HTree d (Nat × Nat)` from a sorted `WM` with keys in `[lo, lo + 2^d)`. -/
def buildHTree : (d : Nat) → Nat → List (Nat × Nat × Nat) → HTree d (Nat × Nat)
  | 0, _, [] => (0, 0)
  | 0, _, (_, p, n) :: r => r.foldl (fun a e => (a.1 + e.2.1, a.2 + e.2.2)) (p, n)
  | d + 1, _, [] => htZero (d + 1) (0, 0)
  | d + 1, lo, xs =>
      let mid := lo + (1 <<< d)
      let sp := splitWMAt mid xs
      (buildHTree d lo sp.1, buildHTree d mid sp.2)

/-- Group a sorted `WM` by `hi >>> dSub`, keeping only groups with `(hi >>> dSub) ⊆ pfx`,
and merge their masked keys `hi &&& ((1 <<< dSub) - 1)` into one sorted `WM`. -/
def groupByPfxAux (dSub pfx maskSub : Nat) (curG : Int) (curAcc : List (Nat × Nat × Nat))
    (groups : List (List (Nat × Nat × Nat))) :
    List (Nat × Nat × Nat) → List (List (Nat × Nat × Nat))
  | [] => if curAcc.isEmpty then groups else curAcc.reverse :: groups
  | (k, p, n) :: r =>
      let g := k >>> dSub
      if (g &&& pfx) != g then groupByPfxAux dSub pfx maskSub curG curAcc groups r
      else
        let gi : Int := Int.ofNat g
        let item := (k &&& maskSub, p, n)
        if gi == curG then groupByPfxAux dSub pfx maskSub curG (item :: curAcc) groups r
        else
          let groups' := if curAcc.isEmpty then groups else curAcc.reverse :: groups
          groupByPfxAux dSub pfx maskSub gi [item] groups' r

def filterMergePfx (dSub pfx : Nat) (wm : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  mergeAllWM (groupByPfxAux dSub pfx ((1 <<< dSub) - 1) (-1) [] [] wm)

end C100a
