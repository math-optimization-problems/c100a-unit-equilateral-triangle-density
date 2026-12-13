module

public import C100a.CombData
public import C100a.CongData0
public import C100a.CongData1
public import C100a.CongData2
public import C100a.CongData3
public import C100a.CongData4
public import C100a.CongData5
public import C100a.CongData6
public import C100a.CongData7
public import C100a.CongData8
public import C100a.CongData9
public import C100a.CongData10
public import C100a.CongData11
public import C100a.CongData12
public import C100a.CongData13
public import C100a.CongData14
public import C100a.CongData15
public import C100a.CombAggData0
public import C100a.CombAggData1
public import C100a.CombAggData2
public import C100a.CombAggData3
public import C100a.CombAggData4
public import C100a.CombAggData5
public import C100a.CombAggData6
public import C100a.CombAggData7
public import C100a.CombAggData8
public import C100a.CombAggData9
public import C100a.CombAggData10
public import C100a.CombAggData11
public import C100a.CombAggData12
public import C100a.CombAggData13
public import C100a.CombAggData14
public import C100a.CombAggData15
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace C100a

abbrev CongRec := Nat × Nat × Nat × Nat × Nat × Int
abbrev CongChunk := Nat × Nat × Nat × List CongRec

def pqSqDist (c1 c2 : Int × Int × Int × Int) : Int × Int :=
  let a := c1.1 - c2.1
  let b := c1.2.1 - c2.2.1
  let c := c1.2.2.1 - c2.2.2.1
  let d := c1.2.2.2 - c2.2.2.2
  (12 * (a * a + b * b + c * c + d * d + a * b + c * d) +
     20 * (a * c + b * d) + 10 * (a * d + b * c),
   2 * (b * c - a * d))

def isSubmask : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, m, t =>
      let h := 2 ^ k
      if m < h then decide (t < h) && isSubmask k m t
      else isSubmask k (m - h) (if t < h then t else t - h)

def listMaskAux : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: rest, seen =>
      if seen.elem i then listMaskAux rest seen
      else 2 ^ i + listMaskAux rest (i :: seen)

def listMask (xs : List Nat) : Nat := listMaskAux xs []

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && noDupNat xs

def unpackVerts : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, code => (code % 32) :: unpackVerts k (code / 32)

def distClass (u v : Nat) : Nat :=
  (distClassMat.getD u []).getD v 0

def checkOneCong (c : CongRec) : Bool :=
  let k := c.1
  let U := unpackVerts k c.2.1
  let V := unpackVerts k c.2.2.1
  let um := c.2.2.2.1
  let vm := c.2.2.2.2.1
  decide (0 < k) &&
  noDupNat U && noDupNat V &&
  U.all (fun u => decide (u < 19)) && V.all (fun v => decide (v < 19)) &&
  decide (um = listMask U) && decide (vm = listMask V) &&
  decide (0 < um) && decide (um < 524288) &&
  decide (0 < vm) && decide (vm < 524288) &&
  (List.range k).all fun a =>
    (List.range a).all fun b =>
      let ua := U.getD a 0
      let ub := U.getD b 0
      let va := V.getD a 0
      let vb := V.getD b 0
      decide (distClass ua ub = distClass va vb)

def checkOneCongChunk (g : CongChunk) : Bool :=
  g.2.2.2.all fun c =>
    checkOneCong c &&
    decide (c.2.2.2.1 / 4096 = g.1) &&
    decide (g.2.1 ≤ c.2.2.2.2.1 / 4096) &&
    decide (c.2.2.2.2.1 / 4096 ≤ g.2.2.1)

def congChunks0 : List CongChunk := [
  (0, 0, 0, congShard0_0), (0, 32, 32, congShard0_1), (1, 34, 35, congShard0_2), (2, 34, 36, congShard0_3),
  (3, 12, 12, congShard0_4), (3, 22, 22, congShard0_5), (3, 32, 34, congShard0_6), (4, 60, 60, congShard0_7),
  (4, 64, 65, congShard0_8), (5, 8, 10, congShard0_9), (5, 22, 24, congShard0_10), (5, 25, 27, congShard0_11),
  (5, 41, 43, congShard0_12), (6, 32, 34, congShard0_13), (8, 100, 100, congShard0_14), (9, 9, 10, congShard0_15),
  (9, 52, 54, congShard0_16), (9, 68, 69, congShard0_17), (10, 16, 18, congShard0_18), (10, 84, 85, congShard0_19),
  (11, 29, 29, congShard0_20), (11, 96, 98, congShard0_21), (16, 83, 84, congShard0_22), (17, 17, 19, congShard0_23),
  (18, 50, 52, congShard0_24), (21, 52, 54, congShard0_25), (21, 60, 60, congShard0_26), (22, 22, 22, congShard0_27),
  (24, 40, 42, congShard0_28), (24, 64, 66, congShard0_29), (25, 68, 69, congShard0_30), (32, 65, 65, congShard0_31),
  (34, 54, 54, congShard0_32), (37, 80, 82, congShard0_33), (40, 69, 69, congShard0_34), (41, 67, 69, congShard0_35),
  (64, 66, 68, congShard0_36), (66, 92, 92, congShard0_37), (66, 96, 96, congShard0_38)
]
def congChunks1 : List CongChunk := [
  (0, 0, 1, congShard1_0), (0, 32, 34, congShard1_1), (0, 84, 85, congShard1_2), (1, 64, 66, congShard1_3),
  (2, 48, 50, congShard1_4), (4, 24, 26, congShard1_5), (4, 43, 45, congShard1_6), (4, 68, 68, congShard1_7),
  (4, 81, 81, congShard1_8), (4, 100, 100, congShard1_9), (5, 11, 13, congShard1_10), (5, 60, 60, congShard1_11),
  (5, 102, 102, congShard1_12), (6, 16, 18, congShard1_13), (8, 72, 74, congShard1_14), (12, 16, 18, congShard1_15),
  (12, 52, 54, congShard1_16), (13, 48, 50, congShard1_17), (16, 40, 42, congShard1_18), (16, 67, 68, congShard1_19),
  (16, 96, 98, congShard1_20), (18, 54, 56, congShard1_21), (20, 32, 32, congShard1_22), (26, 72, 74, congShard1_23),
  (32, 80, 81, congShard1_24), (33, 35, 35, congShard1_25), (33, 74, 75, congShard1_26), (33, 97, 98, congShard1_27),
  (36, 72, 72, congShard1_28), (36, 80, 81, congShard1_29), (37, 48, 50, congShard1_30), (38, 44, 44, congShard1_31),
  (38, 64, 65, congShard1_32), (42, 98, 98, congShard1_33), (60, 68, 69, congShard1_34), (64, 84, 84, congShard1_35),
  (64, 93, 93, congShard1_36), (64, 100, 100, congShard1_37), (66, 74, 76, congShard1_38), (68, 96, 98, congShard1_39),
  (72, 80, 80, congShard1_40), (72, 96, 96, congShard1_41), (97, 106, 107, congShard1_42)
]
def congChunks2 : List CongChunk := [
  (0, 1, 2, congShard2_0), (0, 35, 36, congShard2_1), (1, 35, 37, congShard2_2), (2, 6, 8, congShard2_3),
  (2, 74, 76, congShard2_4), (2, 92, 92, congShard2_5), (3, 3, 5, congShard2_6), (3, 35, 35, congShard2_7),
  (3, 74, 74, congShard2_8), (4, 4, 5, congShard2_9), (5, 28, 29, congShard2_10), (5, 35, 37, congShard2_11),
  (6, 19, 21, congShard2_12), (6, 76, 76, congShard2_13), (8, 10, 12, congShard2_14), (10, 20, 22, congShard2_15),
  (10, 88, 90, congShard2_16), (12, 28, 29, congShard2_17), (12, 32, 34, congShard2_18), (16, 16, 18, congShard2_19),
  (17, 56, 58, congShard2_20), (20, 100, 102, congShard2_21), (24, 44, 44, congShard2_22), (24, 68, 70, congShard2_23),
  (32, 72, 73, congShard2_24), (35, 48, 48, congShard2_25), (35, 80, 81, congShard2_26), (36, 64, 65, congShard2_27),
  (38, 50, 50, congShard2_28), (52, 68, 68, congShard2_29), (52, 100, 100, congShard2_30), (54, 96, 96, congShard2_31),
  (56, 68, 70, congShard2_32), (80, 90, 91, congShard2_33), (80, 104, 106, congShard2_34), (82, 86, 88, congShard2_35),
  (83, 84, 84, congShard2_36), (90, 108, 108, congShard2_37)
]
def congChunks3 : List CongChunk := [
  (0, 2, 3, congShard3_0), (0, 36, 37, congShard3_1), (1, 38, 40, congShard3_2), (2, 26, 28, congShard3_3),
  (2, 64, 64, congShard3_4), (4, 27, 29, congShard3_5), (4, 40, 42, congShard3_6), (4, 56, 58, congShard3_7),
  (4, 96, 96, congShard3_8), (5, 5, 6, congShard3_9), (5, 44, 45, congShard3_10), (6, 8, 10, congShard3_11),
  (8, 28, 29, congShard3_12), (8, 48, 50, congShard3_13), (8, 88, 90, congShard3_14), (10, 80, 80, congShard3_15),
  (11, 25, 25, congShard3_16), (11, 68, 69, congShard3_17), (12, 25, 27, congShard3_18), (12, 64, 64, congShard3_19),
  (12, 68, 69, congShard3_20), (12, 104, 104, congShard3_21), (13, 32, 34, congShard3_22), (16, 18, 20, congShard3_23),
  (17, 60, 60, congShard3_24), (18, 21, 22, congShard3_25), (20, 60, 60, congShard3_26), (20, 68, 70, congShard3_27),
  (24, 60, 60, congShard3_28), (24, 88, 90, congShard3_29), (27, 101, 101, congShard3_30), (32, 73, 74, congShard3_31),
  (35, 96, 98, congShard3_32), (36, 48, 50, congShard3_33), (44, 82, 84, congShard3_34), (58, 84, 85, congShard3_35),
  (64, 80, 82, congShard3_36), (75, 105, 105, congShard3_37), (100, 100, 100, congShard3_38), (107, 107, 107, congShard3_39)
]
def congChunks4 : List CongChunk := [
  (0, 3, 4, congShard4_0), (0, 37, 38, congShard4_1), (0, 92, 93, congShard4_2), (1, 67, 67, congShard4_3),
  (1, 80, 81, congShard4_4), (2, 8, 10, congShard4_5), (2, 37, 38, congShard4_6), (4, 16, 18, congShard4_7),
  (5, 64, 65, congShard4_8), (6, 22, 24, congShard4_9), (8, 64, 64, congShard4_10), (11, 32, 33, congShard4_11),
  (11, 48, 50, congShard4_12), (11, 80, 81, congShard4_13), (11, 98, 98, congShard4_14), (12, 12, 12, congShard4_15),
  (13, 56, 58, congShard4_16), (16, 35, 37, congShard4_17), (18, 66, 68, congShard4_18), (19, 48, 50, congShard4_19),
  (20, 20, 22, congShard4_20), (20, 96, 98, congShard4_21), (22, 64, 65, congShard4_22), (24, 104, 104, congShard4_23),
  (25, 40, 42, congShard4_24), (25, 64, 64, congShard4_25), (25, 80, 80, congShard4_26), (27, 27, 27, congShard4_27),
  (27, 80, 80, congShard4_28), (28, 100, 102, congShard4_29), (32, 36, 38, congShard4_30), (33, 99, 99, congShard4_31),
  (33, 105, 106, congShard4_32), (40, 64, 66, congShard4_33), (58, 102, 102, congShard4_34), (76, 82, 82, congShard4_35),
  (77, 89, 89, congShard4_36), (96, 100, 100, congShard4_37)
]
def congChunks5 : List CongChunk := [
  (0, 4, 5, congShard5_0), (0, 40, 42, congShard5_1), (0, 72, 73, congShard5_2), (0, 96, 96, congShard5_3),
  (1, 9, 11, congShard5_4), (1, 19, 21, congShard5_5), (2, 11, 12, congShard5_6), (2, 22, 24, congShard5_7),
  (2, 38, 40, congShard5_8), (3, 19, 21, congShard5_9), (4, 5, 6, congShard5_10), (5, 32, 32, congShard5_11),
  (5, 38, 40, congShard5_12), (6, 12, 12, congShard5_13), (8, 64, 64, congShard5_14), (8, 84, 85, congShard5_15),
  (8, 104, 104, congShard5_16), (9, 13, 13, congShard5_17), (9, 96, 96, congShard5_18), (10, 10, 12, congShard5_19),
  (12, 80, 80, congShard5_20), (16, 60, 60, congShard5_21), (16, 70, 70, congShard5_22), (16, 90, 91, congShard5_23),
  (18, 80, 82, congShard5_24), (20, 80, 82, congShard5_25), (21, 24, 26, congShard5_26), (21, 80, 81, congShard5_27),
  (22, 38, 38, congShard5_28), (26, 60, 60, congShard5_29), (26, 80, 80, congShard5_30), (29, 44, 44, congShard5_31),
  (29, 60, 60, congShard5_32), (29, 64, 64, congShard5_33), (32, 32, 32, congShard5_34), (33, 104, 105, congShard5_35),
  (38, 80, 81, congShard5_36), (40, 84, 85, congShard5_37), (41, 98, 98, congShard5_38), (42, 65, 66, congShard5_39),
  (52, 64, 65, congShard5_40), (60, 64, 64, congShard5_41), (64, 72, 74, congShard5_42), (64, 90, 92, congShard5_43),
  (64, 108, 109, congShard5_44), (66, 70, 72, congShard5_45), (67, 68, 68, congShard5_46), (67, 96, 97, congShard5_47),
  (97, 97, 98, congShard5_48)
]
def congChunks6 : List CongChunk := [
  (0, 5, 6, congShard6_0), (0, 24, 26, congShard6_1), (0, 80, 82, congShard6_2), (2, 3, 5, congShard6_3),
  (2, 60, 60, congShard6_4), (2, 64, 66, congShard6_5), (4, 32, 32, congShard6_6), (6, 34, 36, congShard6_7),
  (8, 52, 54, congShard6_8), (8, 108, 108, congShard6_9), (9, 20, 22, congShard6_10), (9, 84, 85, congShard6_11),
  (10, 48, 48, congShard6_12), (10, 104, 104, congShard6_13), (11, 13, 13, congShard6_14), (11, 16, 17, congShard6_15),
  (16, 26, 27, congShard6_16), (18, 37, 38, congShard6_17), (20, 41, 43, congShard6_18), (20, 84, 86, congShard6_19),
  (21, 27, 27, congShard6_20), (21, 43, 45, congShard6_21), (22, 34, 35, congShard6_22), (32, 40, 42, congShard6_23),
  (32, 52, 52, congShard6_24), (34, 38, 40, congShard6_25), (44, 68, 69, congShard6_26), (45, 68, 69, congShard6_27),
  (48, 82, 84, congShard6_28), (65, 65, 67, congShard6_29), (66, 88, 90, congShard6_30), (67, 99, 99, congShard6_31),
  (68, 72, 72, congShard6_32), (68, 99, 100, congShard6_33), (72, 100, 100, congShard6_34), (73, 73, 73, congShard6_35),
  (80, 80, 82, congShard6_36), (81, 82, 84, congShard6_37), (84, 96, 98, congShard6_38), (96, 96, 97, congShard6_39)
]
def congChunks7 : List CongChunk := [
  (0, 8, 9, congShard7_0), (0, 43, 44, congShard7_1), (0, 76, 77, congShard7_2), (1, 6, 6, congShard7_3),
  (1, 16, 18, congShard7_4), (1, 97, 99, congShard7_5), (2, 6, 6, congShard7_6), (2, 70, 72, congShard7_7),
  (2, 104, 104, congShard7_8), (2, 108, 108, congShard7_9), (3, 6, 8, congShard7_10), (3, 16, 18, congShard7_11),
  (4, 36, 36, congShard7_12), (6, 41, 43, congShard7_13), (6, 64, 66, congShard7_14), (8, 16, 18, congShard7_15),
  (8, 36, 38, congShard7_16), (9, 32, 34, congShard7_17), (10, 58, 60, congShard7_18), (10, 72, 74, congShard7_19),
  (16, 43, 45, congShard7_20), (16, 74, 75, congShard7_21), (17, 45, 45, congShard7_22), (17, 48, 50, congShard7_23),
  (20, 56, 58, congShard7_24), (21, 40, 42, congShard7_25), (22, 80, 81, congShard7_26), (24, 56, 58, congShard7_27),
  (24, 96, 98, congShard7_28), (28, 80, 82, congShard7_29), (29, 56, 56, congShard7_30), (29, 68, 69, congShard7_31),
  (32, 35, 36, congShard7_32), (34, 34, 35, congShard7_33), (43, 68, 69, congShard7_34), (44, 48, 50, congShard7_35),
  (45, 48, 50, congShard7_36), (45, 85, 85, congShard7_37), (48, 48, 48, congShard7_38), (48, 96, 96, congShard7_39),
  (50, 50, 50, congShard7_40), (52, 80, 81, congShard7_41), (54, 54, 54, congShard7_42), (60, 84, 86, congShard7_43),
  (75, 80, 80, congShard7_44), (76, 88, 88, congShard7_45), (97, 98, 99, congShard7_46)
]
def congChunks8 : List CongChunk := [
  (0, 9, 9, congShard8_0), (0, 48, 50, congShard8_1), (1, 41, 42, congShard8_2), (2, 41, 43, congShard8_3),
  (2, 50, 52, congShard8_4), (3, 29, 29, congShard8_5), (4, 6, 8, congShard8_6), (4, 52, 54, congShard8_7),
  (6, 44, 45, congShard8_8), (6, 80, 82, congShard8_9), (8, 24, 26, congShard8_10), (10, 28, 29, congShard8_11),
  (10, 74, 74, congShard8_12), (11, 64, 64, congShard8_13), (16, 52, 54, congShard8_14), (17, 32, 34, congShard8_15),
  (18, 18, 20, congShard8_16), (20, 48, 50, congShard8_17), (25, 26, 28, congShard8_18), (25, 56, 58, congShard8_19),
  (26, 29, 29, congShard8_20), (26, 56, 58, congShard8_21), (26, 64, 64, congShard8_22), (26, 84, 85, congShard8_23),
  (27, 84, 85, congShard8_24), (28, 44, 44, congShard8_25), (28, 60, 60, congShard8_26), (28, 84, 86, congShard8_27),
  (32, 84, 84, congShard8_28), (32, 100, 100, congShard8_29), (33, 38, 38, congShard8_30), (33, 64, 65, congShard8_31),
  (35, 99, 99, congShard8_32), (36, 36, 38, congShard8_33), (42, 50, 50, congShard8_34), (42, 68, 69, congShard8_35),
  (43, 80, 80, congShard8_36), (43, 98, 99, congShard8_37), (54, 64, 65, congShard8_38), (65, 84, 84, congShard8_39),
  (65, 99, 99, congShard8_40), (66, 80, 82, congShard8_41), (82, 90, 92, congShard8_42), (91, 109, 109, congShard8_43)
]
def congChunks9 : List CongChunk := [
  (0, 9, 10, congShard9_0), (0, 50, 52, congShard9_1), (1, 42, 43, congShard9_2), (2, 44, 44, congShard9_3),
  (2, 54, 56, congShard9_4), (4, 20, 22, congShard9_5), (4, 48, 50, congShard9_6), (6, 48, 50, congShard9_7),
  (9, 40, 42, congShard9_8), (10, 64, 64, congShard9_9), (16, 37, 38, congShard9_10), (16, 64, 66, congShard9_11),
  (17, 65, 65, congShard9_12), (18, 26, 28, congShard9_13), (18, 74, 76, congShard9_14), (19, 19, 21, congShard9_15),
  (19, 64, 65, congShard9_16), (20, 24, 26, congShard9_17), (20, 35, 36, congShard9_18), (24, 100, 102, congShard9_19),
  (28, 28, 29, congShard9_20), (28, 64, 66, congShard9_21), (32, 64, 65, congShard9_22), (34, 50, 50, congShard9_23),
  (44, 52, 54, congShard9_24), (44, 85, 85, congShard9_25), (45, 64, 64, congShard9_26), (45, 82, 84, congShard9_27),
  (58, 80, 81, congShard9_28), (66, 84, 86, congShard9_29), (67, 84, 84, congShard9_30), (68, 68, 68, congShard9_31),
  (68, 82, 83, congShard9_32), (70, 82, 82, congShard9_33), (72, 72, 72, congShard9_34), (75, 96, 96, congShard9_35),
  (93, 93, 93, congShard9_36), (106, 106, 106, congShard9_37)
]
def congChunks10 : List CongChunk := [
  (0, 10, 11, congShard10_0), (0, 52, 54, congShard10_1), (1, 13, 13, congShard10_2), (1, 32, 33, congShard10_3),
  (2, 32, 34, congShard10_4), (4, 12, 13, congShard10_5), (5, 48, 50, congShard10_6), (6, 28, 28, congShard10_7),
  (6, 88, 90, congShard10_8), (8, 20, 22, congShard10_9), (8, 68, 69, congShard10_10), (8, 74, 76, congShard10_11),
  (10, 64, 66, congShard10_12), (11, 104, 106, congShard10_13), (12, 36, 38, congShard10_14), (16, 24, 26, congShard10_15),
  (18, 32, 34, congShard10_16), (21, 65, 65, congShard10_17), (22, 26, 26, congShard10_18), (24, 72, 74, congShard10_19),
  (32, 67, 67, congShard10_20), (33, 107, 107, congShard10_21), (35, 64, 66, congShard10_22), (48, 52, 52, congShard10_23),
  (50, 54, 54, congShard10_24), (52, 52, 54, congShard10_25), (52, 96, 96, congShard10_26), (54, 80, 81, congShard10_27),
  (56, 72, 72, congShard10_28), (56, 81, 81, congShard10_29), (66, 66, 68, congShard10_30), (74, 96, 96, congShard10_31)
]
def congChunks11 : List CongChunk := [
  (0, 11, 13, congShard11_0), (0, 27, 29, congShard11_1), (1, 22, 22, congShard11_2), (1, 33, 34, congShard11_3),
  (2, 34, 34, congShard11_4), (4, 13, 13, congShard11_5), (4, 19, 20, congShard11_6), (5, 81, 81, congShard11_7),
  (6, 6, 8, congShard11_8), (8, 80, 80, congShard11_9), (9, 36, 38, congShard11_10), (9, 64, 65, congShard11_11),
  (12, 72, 74, congShard11_12), (13, 13, 13, congShard11_13), (13, 68, 69, congShard11_14), (16, 32, 34, congShard11_15),
  (17, 42, 44, congShard11_16), (17, 52, 54, congShard11_17), (18, 34, 36, congShard11_18), (21, 21, 22, congShard11_19),
  (22, 50, 52, congShard11_20), (32, 48, 48, congShard11_21), (34, 41, 43, congShard11_22), (34, 64, 65, congShard11_23),
  (48, 64, 65, congShard11_24), (48, 80, 82, congShard11_25), (73, 96, 96, congShard11_26)
]
def congChunks12 : List CongChunk := [
  (0, 16, 17, congShard12_0), (0, 56, 56, congShard12_1), (0, 68, 69, congShard12_2), (0, 100, 101, congShard12_3),
  (1, 3, 5, congShard12_4), (2, 21, 22, congShard12_5), (3, 25, 25, congShard12_6), (3, 80, 81, congShard12_7),
  (4, 9, 11, congShard12_8), (5, 16, 18, congShard12_9), (8, 10, 10, congShard12_10), (10, 32, 32, congShard12_11),
  (11, 20, 21, congShard12_12), (12, 19, 21, congShard12_13), (12, 84, 85, congShard12_14), (13, 35, 36, congShard12_15),
  (13, 80, 82, congShard12_16), (16, 86, 86, congShard12_17), (17, 28, 28, congShard12_18), (17, 35, 37, congShard12_19),
  (18, 40, 42, congShard12_20), (18, 60, 60, congShard12_21), (18, 64, 66, congShard12_22), (22, 96, 96, congShard12_23),
  (24, 28, 29, congShard12_24), (24, 84, 86, congShard12_25), (25, 84, 85, congShard12_26), (26, 68, 69, congShard12_27),
  (27, 68, 69, congShard12_28), (28, 56, 58, congShard12_29), (28, 96, 98, congShard12_30), (32, 48, 48, congShard12_31),
  (32, 74, 75, congShard12_32), (34, 80, 81, congShard12_33), (36, 44, 44, congShard12_34), (36, 52, 52, congShard12_35),
  (42, 54, 54, congShard12_36), (42, 80, 80, congShard12_37), (42, 84, 85, congShard12_38), (43, 84, 85, congShard12_39),
  (44, 64, 64, congShard12_40), (48, 76, 77, congShard12_41), (48, 88, 90, congShard12_42), (74, 80, 82, congShard12_43),
  (74, 104, 104, congShard12_44)
]
def congChunks13 : List CongChunk := [
  (0, 17, 19, congShard13_0), (0, 22, 24, congShard13_1), (0, 88, 89, congShard13_2), (1, 43, 43, congShard13_3),
  (2, 16, 18, congShard13_4), (2, 84, 86, congShard13_5), (2, 88, 90, congShard13_6), (2, 96, 96, congShard13_7),
  (3, 38, 38, congShard13_8), (3, 64, 65, congShard13_9), (5, 19, 21, congShard13_10), (6, 52, 54, congShard13_11),
  (8, 32, 34, congShard13_12), (8, 96, 96, congShard13_13), (10, 35, 35, congShard13_14), (10, 38, 40, congShard13_15),
  (10, 54, 56, congShard13_16), (10, 68, 69, congShard13_17), (10, 96, 96, congShard13_18), (16, 48, 50, congShard13_19),
  (17, 20, 22, congShard13_20), (18, 44, 45, congShard13_21), (18, 70, 72, congShard13_22), (18, 88, 90, congShard13_23),
  (18, 104, 104, congShard13_24), (19, 22, 22, congShard13_25), (19, 36, 37, congShard13_26), (21, 56, 58, congShard13_27),
  (22, 54, 54, congShard13_28), (25, 44, 44, congShard13_29), (25, 60, 60, congShard13_30), (26, 26, 28, congShard13_31),
  (26, 100, 100, congShard13_32), (32, 96, 97, congShard13_33), (33, 42, 43, congShard13_34), (33, 96, 97, congShard13_35),
  (36, 68, 68, congShard13_36), (36, 96, 96, congShard13_37), (38, 38, 38, congShard13_38), (41, 84, 85, congShard13_39),
  (43, 65, 66, congShard13_40), (48, 90, 91, congShard13_41), (56, 64, 66, congShard13_42), (56, 84, 85, congShard13_43),
  (64, 64, 66, congShard13_44)
]
def congChunks14 : List CongChunk := [
  (0, 20, 20, congShard14_0), (0, 64, 65, congShard14_1), (1, 48, 50, congShard14_2), (1, 52, 54, congShard14_3),
  (2, 2, 3, congShard14_4), (2, 66, 68, congShard14_5), (3, 42, 42, congShard14_6), (3, 96, 98, congShard14_7),
  (4, 32, 34, congShard14_8), (5, 52, 52, congShard14_9), (5, 56, 58, congShard14_10), (6, 38, 40, congShard14_11),
  (6, 108, 108, congShard14_12), (8, 8, 10, congShard14_13), (10, 24, 26, congShard14_14), (12, 48, 50, congShard14_15),
  (13, 52, 52, congShard14_16), (13, 84, 85, congShard14_17), (16, 27, 28, congShard14_18), (16, 56, 58, congShard14_19),
  (16, 80, 82, congShard14_20), (16, 100, 102, congShard14_21), (19, 80, 81, congShard14_22), (20, 38, 40, congShard14_23),
  (20, 52, 54, congShard14_24), (24, 80, 82, congShard14_25), (26, 88, 90, congShard14_26), (29, 40, 42, congShard14_27),
  (29, 84, 85, congShard14_28), (33, 80, 81, congShard14_29), (33, 98, 99, congShard14_30), (36, 100, 100, congShard14_31),
  (38, 54, 54, congShard14_32), (41, 64, 66, congShard14_33), (50, 80, 81, congShard14_34), (65, 96, 98, congShard14_35)
]
def congChunks15 : List CongChunk := [
  (0, 20, 22, congShard15_0), (0, 65, 66, congShard15_1), (1, 1, 3, congShard15_2), (2, 18, 20, congShard15_3),
  (2, 80, 82, congShard15_4), (3, 104, 106, congShard15_5), (4, 36, 38, congShard15_6), (6, 37, 38, congShard15_7),
  (9, 48, 50, congShard15_8), (9, 65, 66, congShard15_9), (11, 84, 85, congShard15_10), (12, 22, 24, congShard15_11),
  (12, 90, 90, congShard15_12), (13, 20, 21, congShard15_13), (16, 20, 22, congShard15_14), (17, 38, 40, congShard15_15),
  (17, 80, 82, congShard15_16), (18, 92, 92, congShard15_17), (18, 108, 108, congShard15_18), (19, 27, 27, congShard15_19),
  (20, 27, 29, congShard15_20), (20, 32, 34, congShard15_21), (20, 44, 45, congShard15_22), (20, 64, 66, congShard15_23),
  (22, 42, 44, congShard15_24), (24, 24, 26, congShard15_25), (28, 40, 42, congShard15_26), (28, 68, 70, congShard15_27),
  (32, 65, 67, congShard15_28), (34, 96, 96, congShard15_29), (35, 35, 35, congShard15_30), (37, 37, 37, congShard15_31),
  (37, 64, 65, congShard15_32), (38, 96, 96, congShard15_33), (40, 42, 42, congShard15_34), (40, 56, 56, congShard15_35),
  (40, 66, 68, congShard15_36), (48, 100, 100, congShard15_37), (50, 64, 65, congShard15_38), (58, 68, 69, congShard15_39),
  (64, 75, 77, congShard15_40), (64, 96, 97, congShard15_41), (80, 96, 96, congShard15_42), (80, 107, 107, congShard15_43),
  (82, 82, 84, congShard15_44), (84, 99, 99, congShard15_45), (92, 92, 92, congShard15_46), (97, 104, 106, congShard15_47)
]

def checkCongChunks (cs : List CongChunk) : Bool :=
  cs.all checkOneCongChunk

def congShardList : List (List CongChunk) := [
  congChunks0, congChunks1, congChunks2, congChunks3, congChunks4, congChunks5, congChunks6, congChunks7, congChunks8, congChunks9, congChunks10, congChunks11, congChunks12, congChunks13, congChunks14, congChunks15
]

def allCongChunks : List CongChunk := congShardList.flatten

def allCongs : List CongRec := (allCongChunks.map fun g => g.2.2.2).flatten

def vertTerms : List (Nat × Int) :=
  (List.range 19).map (fun i => (2 ^ i, vInt.getD i 0))

def pairTermList : List (Nat × Int) :=
  pairWeights.map (fun p => (2 ^ p.1 + 2 ^ p.2.1, p.2.2.2))

def congTermsOf (ch : List CongRec) : List (Nat × Int) :=
  ch.flatMap (fun c => [(c.2.2.2.1, c.2.2.2.2.2), (c.2.2.2.2.1, -c.2.2.2.2.2)])

def rawTermList : List (Nat × Int) :=
  vertTerms ++ pairTermList ++ congTermsOf allCongs

def evalTerms (k : Nat) (L : List (Nat × Int)) (m : Nat) : Int :=
  (L.map fun p => if isSubmask k m p.1 then p.2 else 0).sum

def unitTriMasks : List Nat :=
  unitTris.map fun t => 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2

abbrev Hyper : Nat → Type → Type
  | 0, α => α
  | k + 1, α => Hyper k α × Hyper k α

def hyperReplicate {α : Type} (v : α) : ∀ k, Hyper k α
  | 0 => v
  | k + 1 => let x := hyperReplicate v k; (x, x)

def hyperGet {α : Type} : ∀ k, Hyper k α → Nat → α
  | 0, x, _ => x
  | k + 1, (l, r), m => if m < 2 ^ k then hyperGet k l m else hyperGet k r (m - 2 ^ k)

def pow2Fast : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | k => 2 ^ k

def hyperAddAt : ∀ k, Nat → Int → Hyper k Int → Hyper k Int
  | 0, _, w, x => x + w
  | k + 1, idx, w, (l, r) =>
      let h := pow2Fast k
      if idx < h then (hyperAddAt k idx w l, r)
      else (l, hyperAddAt k (idx - h) w r)

def hyperOrAt : ∀ k, Nat → Hyper k Bool → Hyper k Bool
  | 0, _, _ => true
  | k + 1, idx, (l, r) =>
      let h := pow2Fast k
      if idx < h then (hyperOrAt k idx l, r)
      else (l, hyperOrAt k (idx - h) r)

def hyperZip {α β γ : Type} (f : α → β → γ) : ∀ k, Hyper k α → Hyper k β → Hyper k γ
  | 0, x, y => f x y
  | k + 1, (l1, r1), (l2, r2) => (hyperZip f k l1 l2, hyperZip f k r1 r2)

def hyperAll {α : Type} (p : α → Bool) : ∀ k, Hyper k α → Bool
  | 0, x => p x
  | k + 1, (l, r) => hyperAll p k l && hyperAll p k r

def hyperBeqInt : ∀ k, Hyper k Int → Hyper k Int → Bool
  | 0, x, y => x == y
  | k + 1, (l1, r1), (l2, r2) => hyperBeqInt k l1 l2 && hyperBeqInt k r1 r2

def hyperSosInt : ∀ k, Hyper k Int → Hyper k Int
  | 0, x => x
  | k + 1, (l, r) =>
      let l' := hyperSosInt k l
      let r' := hyperSosInt k r
      (l', hyperZip (· + ·) k l' r')

def hyperSosOr : ∀ k, Hyper k Bool → Hyper k Bool
  | 0, x => x
  | k + 1, (l, r) =>
      let l' := hyperSosOr k l
      let r' := hyperSosOr k r
      (l', hyperZip (· || ·) k l' r')

def addOptHyper (k : Nat) : Option (Hyper k Int) → Option (Hyper k Int) → Option (Hyper k Int)
  | none, y => y
  | x, none => x
  | some x, some y => some (hyperZip (· + ·) k x y)

def sumOptPairPass (k : Nat) : List (Option (Hyper k Int)) → List (Option (Hyper k Int))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => addOptHyper k x y :: sumOptPairPass k rest

def sumOptTreeAux (k : Nat) : Nat → List (Option (Hyper k Int)) → Option (Hyper k Int)
  | 0, [] => none
  | 0, x :: _ => x
  | _ + 1, [] => none
  | _ + 1, [x] => x
  | fuel + 1, xs => sumOptTreeAux k fuel (sumOptPairPass k xs)

def sumOptTree (k : Nat) (xs : List (Option (Hyper k Int))) : Hyper k Int :=
  match sumOptTreeAux k 8 xs with
  | none => hyperReplicate 0 k
  | some h => h

def scatterLoListInto (acc : Hyper 12 Int) (L : List (Nat × Int)) : Hyper 12 Int :=
  L.foldl (fun h p => hyperAddAt 12 (p.1 % 4096) p.2 h) acc

def scatterLoChunksInto (acc : Hyper 12 Int) (cs : List (List (Nat × Int))) : Hyper 12 Int :=
  cs.foldl scatterLoListInto acc

def scatterRawBucketInto (b : Nat) (acc : Hyper 12 Int) (L : List (Nat × Int)) : Hyper 12 Int :=
  L.foldl (fun h p => if p.1 / 4096 == b then hyperAddAt 12 (p.1 % 4096) p.2 h else h) acc

def scatterCongInto (b : Nat) (acc : Hyper 12 Int) (ch : List CongRec) : Hyper 12 Int :=
  ch.foldl (fun h c =>
    let um := c.2.2.2.1
    let vm := c.2.2.2.2.1
    let w := c.2.2.2.2.2
    let h1 := if um / 4096 == b then hyperAddAt 12 (um % 4096) w h else h
    if vm / 4096 == b then hyperAddAt 12 (vm % 4096) (-w) h1 else h1) acc

def scatterGuardedCongInto (b : Nat) (acc : Hyper 12 Int) (g : CongChunk) : Hyper 12 Int :=
  if b == g.1 || (decide (g.2.1 ≤ b) && decide (b ≤ g.2.2.1)) then
    scatterCongInto b acc g.2.2.2
  else
    acc

def rawBucketHyper (b : Nat) : Hyper 12 Int :=
  let h0 := scatterRawBucketInto b (hyperReplicate 0 12) vertTerms
  let h1 := scatterRawBucketInto b h0 pairTermList
  allCongChunks.foldl (scatterGuardedCongInto b) h1

def aggBucketChunks : Nat → List (List (Nat × Int))
  | 0 => [aggBucket0_0, aggBucket0_1, aggBucket0_2, aggBucket0_3, aggBucket0_4, aggBucket0_5, aggBucket0_6, aggBucket0_7, aggBucket0_8, aggBucket0_9, aggBucket0_10, aggBucket0_11, aggBucket0_12, aggBucket0_13, aggBucket0_14, aggBucket0_15, aggBucket0_16, aggBucket0_17, aggBucket0_18, aggBucket0_19, aggBucket0_20, aggBucket0_21, aggBucket0_22, aggBucket0_23, aggBucket0_24, aggBucket0_25, aggBucket0_26, aggBucket0_27, aggBucket0_28, aggBucket0_29, aggBucket0_30, aggBucket0_31, aggBucket0_32, aggBucket0_33, aggBucket0_34, aggBucket0_35, aggBucket0_36, aggBucket0_37, aggBucket0_38, aggBucket0_39]
  | 1 => [aggBucket1_0, aggBucket1_1, aggBucket1_2, aggBucket1_3, aggBucket1_4, aggBucket1_5, aggBucket1_6, aggBucket1_7, aggBucket1_8, aggBucket1_9, aggBucket1_10, aggBucket1_11, aggBucket1_12, aggBucket1_13, aggBucket1_14]
  | 2 => [aggBucket2_0, aggBucket2_1, aggBucket2_2, aggBucket2_3, aggBucket2_4, aggBucket2_5, aggBucket2_6, aggBucket2_7, aggBucket2_8, aggBucket2_9, aggBucket2_10, aggBucket2_11, aggBucket2_12, aggBucket2_13, aggBucket2_14, aggBucket2_15, aggBucket2_16, aggBucket2_17, aggBucket2_18, aggBucket2_19, aggBucket2_20, aggBucket2_21, aggBucket2_22, aggBucket2_23, aggBucket2_24, aggBucket2_25]
  | 3 => [aggBucket3_0, aggBucket3_1, aggBucket3_2, aggBucket3_3, aggBucket3_4, aggBucket3_5, aggBucket3_6]
  | 4 => [aggBucket4_0, aggBucket4_1, aggBucket4_2, aggBucket4_3, aggBucket4_4, aggBucket4_5, aggBucket4_6, aggBucket4_7, aggBucket4_8, aggBucket4_9, aggBucket4_10, aggBucket4_11, aggBucket4_12, aggBucket4_13, aggBucket4_14, aggBucket4_15, aggBucket4_16, aggBucket4_17, aggBucket4_18, aggBucket4_19]
  | 5 => [aggBucket5_0, aggBucket5_1, aggBucket5_2, aggBucket5_3, aggBucket5_4, aggBucket5_5]
  | 6 => [aggBucket6_0, aggBucket6_1, aggBucket6_2, aggBucket6_3, aggBucket6_4, aggBucket6_5, aggBucket6_6, aggBucket6_7, aggBucket6_8, aggBucket6_9, aggBucket6_10, aggBucket6_11, aggBucket6_12, aggBucket6_13, aggBucket6_14]
  | 7 => []
  | 8 => [aggBucket8_0, aggBucket8_1, aggBucket8_2, aggBucket8_3, aggBucket8_4, aggBucket8_5, aggBucket8_6, aggBucket8_7, aggBucket8_8, aggBucket8_9, aggBucket8_10, aggBucket8_11, aggBucket8_12, aggBucket8_13, aggBucket8_14, aggBucket8_15]
  | 9 => [aggBucket9_0, aggBucket9_1, aggBucket9_2, aggBucket9_3, aggBucket9_4]
  | 10 => [aggBucket10_0, aggBucket10_1, aggBucket10_2, aggBucket10_3, aggBucket10_4, aggBucket10_5, aggBucket10_6, aggBucket10_7, aggBucket10_8, aggBucket10_9, aggBucket10_10, aggBucket10_11, aggBucket10_12, aggBucket10_13]
  | 11 => [aggBucket11_0, aggBucket11_1, aggBucket11_2, aggBucket11_3, aggBucket11_4]
  | 12 => [aggBucket12_0, aggBucket12_1, aggBucket12_2, aggBucket12_3, aggBucket12_4, aggBucket12_5, aggBucket12_6, aggBucket12_7]
  | 13 => [aggBucket13_0, aggBucket13_1, aggBucket13_2]
  | 14 => []
  | 15 => []
  | 16 => [aggBucket16_0, aggBucket16_1, aggBucket16_2, aggBucket16_3, aggBucket16_4, aggBucket16_5, aggBucket16_6, aggBucket16_7, aggBucket16_8, aggBucket16_9, aggBucket16_10, aggBucket16_11, aggBucket16_12, aggBucket16_13, aggBucket16_14, aggBucket16_15, aggBucket16_16, aggBucket16_17, aggBucket16_18, aggBucket16_19, aggBucket16_20]
  | 17 => [aggBucket17_0, aggBucket17_1, aggBucket17_2, aggBucket17_3, aggBucket17_4]
  | 18 => [aggBucket18_0, aggBucket18_1, aggBucket18_2, aggBucket18_3, aggBucket18_4, aggBucket18_5, aggBucket18_6, aggBucket18_7, aggBucket18_8, aggBucket18_9, aggBucket18_10, aggBucket18_11, aggBucket18_12]
  | 19 => [aggBucket19_0, aggBucket19_1, aggBucket19_2]
  | 20 => [aggBucket20_0, aggBucket20_1, aggBucket20_2, aggBucket20_3, aggBucket20_4, aggBucket20_5, aggBucket20_6, aggBucket20_7, aggBucket20_8, aggBucket20_9, aggBucket20_10, aggBucket20_11, aggBucket20_12]
  | 21 => [aggBucket21_0, aggBucket21_1, aggBucket21_2]
  | 22 => [aggBucket22_0, aggBucket22_1, aggBucket22_2, aggBucket22_3, aggBucket22_4, aggBucket22_5, aggBucket22_6]
  | 23 => []
  | 24 => [aggBucket24_0, aggBucket24_1, aggBucket24_2, aggBucket24_3, aggBucket24_4, aggBucket24_5, aggBucket24_6, aggBucket24_7]
  | 25 => [aggBucket25_0, aggBucket25_1, aggBucket25_2]
  | 26 => [aggBucket26_0, aggBucket26_1, aggBucket26_2, aggBucket26_3, aggBucket26_4, aggBucket26_5]
  | 27 => [aggBucket27_0, aggBucket27_1]
  | 28 => [aggBucket28_0, aggBucket28_1, aggBucket28_2, aggBucket28_3]
  | 29 => [aggBucket29_0, aggBucket29_1]
  | 30 => []
  | 31 => []
  | 32 => [aggBucket32_0, aggBucket32_1, aggBucket32_2, aggBucket32_3, aggBucket32_4, aggBucket32_5, aggBucket32_6, aggBucket32_7, aggBucket32_8, aggBucket32_9, aggBucket32_10, aggBucket32_11, aggBucket32_12, aggBucket32_13, aggBucket32_14, aggBucket32_15, aggBucket32_16, aggBucket32_17, aggBucket32_18, aggBucket32_19, aggBucket32_20, aggBucket32_21, aggBucket32_22, aggBucket32_23]
  | 33 => [aggBucket33_0, aggBucket33_1, aggBucket33_2, aggBucket33_3, aggBucket33_4, aggBucket33_5, aggBucket33_6, aggBucket33_7, aggBucket33_8, aggBucket33_9, aggBucket33_10]
  | 34 => [aggBucket34_0, aggBucket34_1, aggBucket34_2, aggBucket34_3, aggBucket34_4, aggBucket34_5, aggBucket34_6, aggBucket34_7, aggBucket34_8, aggBucket34_9, aggBucket34_10, aggBucket34_11, aggBucket34_12, aggBucket34_13]
  | 35 => [aggBucket35_0, aggBucket35_1, aggBucket35_2, aggBucket35_3]
  | 36 => [aggBucket36_0, aggBucket36_1, aggBucket36_2, aggBucket36_3, aggBucket36_4, aggBucket36_5, aggBucket36_6, aggBucket36_7, aggBucket36_8, aggBucket36_9, aggBucket36_10, aggBucket36_11]
  | 37 => [aggBucket37_0, aggBucket37_1]
  | 38 => [aggBucket38_0, aggBucket38_1, aggBucket38_2, aggBucket38_3, aggBucket38_4, aggBucket38_5, aggBucket38_6, aggBucket38_7]
  | 39 => []
  | 40 => [aggBucket40_0, aggBucket40_1, aggBucket40_2, aggBucket40_3, aggBucket40_4]
  | 41 => [aggBucket41_0, aggBucket41_1, aggBucket41_2, aggBucket41_3]
  | 42 => [aggBucket42_0, aggBucket42_1, aggBucket42_2, aggBucket42_3]
  | 43 => [aggBucket43_0, aggBucket43_1, aggBucket43_2]
  | 44 => [aggBucket44_0, aggBucket44_1]
  | 45 => [aggBucket45_0, aggBucket45_1]
  | 46 => []
  | 47 => []
  | 48 => [aggBucket48_0, aggBucket48_1, aggBucket48_2, aggBucket48_3, aggBucket48_4, aggBucket48_5, aggBucket48_6, aggBucket48_7, aggBucket48_8, aggBucket48_9, aggBucket48_10, aggBucket48_11, aggBucket48_12]
  | 49 => []
  | 50 => [aggBucket50_0, aggBucket50_1, aggBucket50_2, aggBucket50_3, aggBucket50_4, aggBucket50_5, aggBucket50_6, aggBucket50_7]
  | 51 => []
  | 52 => [aggBucket52_0, aggBucket52_1, aggBucket52_2, aggBucket52_3, aggBucket52_4, aggBucket52_5, aggBucket52_6]
  | 53 => []
  | 54 => [aggBucket54_0, aggBucket54_1, aggBucket54_2, aggBucket54_3]
  | 55 => []
  | 56 => [aggBucket56_0, aggBucket56_1, aggBucket56_2]
  | 57 => []
  | 58 => [aggBucket58_0, aggBucket58_1]
  | 59 => []
  | 60 => [aggBucket60_0, aggBucket60_1]
  | 61 => []
  | 62 => []
  | 63 => []
  | 64 => [aggBucket64_0, aggBucket64_1, aggBucket64_2, aggBucket64_3, aggBucket64_4, aggBucket64_5, aggBucket64_6, aggBucket64_7, aggBucket64_8, aggBucket64_9, aggBucket64_10, aggBucket64_11, aggBucket64_12, aggBucket64_13, aggBucket64_14, aggBucket64_15, aggBucket64_16, aggBucket64_17, aggBucket64_18]
  | 65 => [aggBucket65_0, aggBucket65_1, aggBucket65_2, aggBucket65_3, aggBucket65_4, aggBucket65_5, aggBucket65_6, aggBucket65_7, aggBucket65_8, aggBucket65_9, aggBucket65_10]
  | 66 => [aggBucket66_0, aggBucket66_1, aggBucket66_2, aggBucket66_3, aggBucket66_4, aggBucket66_5, aggBucket66_6, aggBucket66_7, aggBucket66_8, aggBucket66_9]
  | 67 => [aggBucket67_0, aggBucket67_1, aggBucket67_2, aggBucket67_3]
  | 68 => [aggBucket68_0, aggBucket68_1, aggBucket68_2, aggBucket68_3]
  | 69 => [aggBucket69_0, aggBucket69_1, aggBucket69_2]
  | 70 => [aggBucket70_0, aggBucket70_1, aggBucket70_2]
  | 71 => []
  | 72 => [aggBucket72_0, aggBucket72_1, aggBucket72_2, aggBucket72_3, aggBucket72_4, aggBucket72_5]
  | 73 => [aggBucket73_0, aggBucket73_1, aggBucket73_2]
  | 74 => [aggBucket74_0, aggBucket74_1, aggBucket74_2, aggBucket74_3, aggBucket74_4]
  | 75 => [aggBucket75_0, aggBucket75_1]
  | 76 => [aggBucket76_0]
  | 77 => [aggBucket77_0]
  | 78 => []
  | 79 => []
  | 80 => [aggBucket80_0, aggBucket80_1, aggBucket80_2, aggBucket80_3, aggBucket80_4, aggBucket80_5]
  | 81 => [aggBucket81_0, aggBucket81_1, aggBucket81_2]
  | 82 => [aggBucket82_0, aggBucket82_1, aggBucket82_2, aggBucket82_3]
  | 83 => [aggBucket83_0, aggBucket83_1]
  | 84 => [aggBucket84_0, aggBucket84_1, aggBucket84_2]
  | 85 => [aggBucket85_0, aggBucket85_1]
  | 86 => [aggBucket86_0, aggBucket86_1]
  | 87 => []
  | 88 => [aggBucket88_0, aggBucket88_1, aggBucket88_2]
  | 89 => [aggBucket89_0, aggBucket89_1]
  | 90 => [aggBucket90_0, aggBucket90_1]
  | 91 => [aggBucket91_0]
  | 92 => [aggBucket92_0]
  | 93 => [aggBucket93_0]
  | 94 => []
  | 95 => []
  | 96 => [aggBucket96_0, aggBucket96_1, aggBucket96_2, aggBucket96_3, aggBucket96_4, aggBucket96_5, aggBucket96_6, aggBucket96_7, aggBucket96_8, aggBucket96_9, aggBucket96_10]
  | 97 => [aggBucket97_0, aggBucket97_1, aggBucket97_2, aggBucket97_3, aggBucket97_4, aggBucket97_5, aggBucket97_6]
  | 98 => [aggBucket98_0, aggBucket98_1, aggBucket98_2, aggBucket98_3, aggBucket98_4]
  | 99 => [aggBucket99_0, aggBucket99_1, aggBucket99_2]
  | 100 => [aggBucket100_0, aggBucket100_1, aggBucket100_2]
  | 101 => [aggBucket101_0]
  | 102 => [aggBucket102_0, aggBucket102_1]
  | 103 => []
  | 104 => [aggBucket104_0, aggBucket104_1, aggBucket104_2]
  | 105 => [aggBucket105_0, aggBucket105_1]
  | 106 => [aggBucket106_0, aggBucket106_1]
  | 107 => [aggBucket107_0]
  | 108 => [aggBucket108_0]
  | 109 => [aggBucket109_0]
  | 110 => []
  | 111 => []
  | 112 => []
  | 113 => []
  | 114 => []
  | 115 => []
  | 116 => []
  | 117 => []
  | 118 => []
  | 119 => []
  | 120 => []
  | 121 => []
  | 122 => []
  | 123 => []
  | 124 => []
  | 125 => []
  | 126 => []
  | 127 => []
  | _ => []

def aggBucketHyper (b : Nat) : Hyper 12 Int :=
  scatterLoChunksInto (hyperReplicate 0 12) (aggBucketChunks b)

def shardBucketHyper (hi : Nat) : Hyper 12 Int :=
  sumOptTree 12 ((List.range 128).map fun b =>
    if isSubmask 7 hi b then some (aggBucketHyper b) else none)

def triHyperShard (hi : Nat) : Hyper 12 Bool :=
  unitTriMasks.foldl (fun acc tm =>
    if isSubmask 7 hi (tm / 4096) then hyperOrAt 12 (tm % 4096) acc else acc)
    (hyperReplicate false 12)

def hasHiTri (hi : Nat) : Bool :=
  unitTriMasks.any fun tm => (tm % 4096 == 0) && isSubmask 7 hi (tm / 4096)

def checkShardHyper (hi : Nat) : Bool :=
  if hasHiTri hi then true
  else
    let scores := hyperSosInt 12 (shardBucketHyper hi)
    let tris := hyperSosOr 12 (triHyperShard hi)
    hyperAll (fun x => x) 12 (hyperZip (fun sc hasTri => hasTri || decide (sc ≤ bInt)) 12 scores tris)

end C100a
