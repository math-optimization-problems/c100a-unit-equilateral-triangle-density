module

public import C100a.CombSound
public import C100a.CongCheck0
public import C100a.CongCheck1
public import C100a.CongCheck2
public import C100a.CongCheck3
public import C100a.CongCheck4
public import C100a.CongCheck5
public import C100a.CongCheck6
public import C100a.CongCheck7
public import C100a.CongCheck8
public import C100a.CongCheck9
public import C100a.CongCheck10
public import C100a.CongCheck11
public import C100a.CongCheck12
public import C100a.CongCheck13
public import C100a.CongCheck14
public import C100a.CongCheck15
public import C100a.CombAggCheck0
public import C100a.CombAggCheck1
public import C100a.CombAggCheck2
public import C100a.CombAggCheck3
public import C100a.CombAggCheck4
public import C100a.CombAggCheck5
public import C100a.CombAggCheck6
public import C100a.CombAggCheck7
public import C100a.CombAggCheck8
public import C100a.CombAggCheck9
public import C100a.CombAggCheck10
public import C100a.CombAggCheck11
public import C100a.CombAggCheck12
public import C100a.CombAggCheck13
public import C100a.CombAggCheck14
public import C100a.CombAggCheck15
public import C100a.CombShard0
public import C100a.CombShard1
public import C100a.CombShard2
public import C100a.CombShard3
public import C100a.CombShard4
public import C100a.CombShard5
public import C100a.CombShard6
public import C100a.CombShard7
public import C100a.CombShard8
public import C100a.CombShard9
public import C100a.CombShard10
public import C100a.CombShard11
public import C100a.CombShard12
public import C100a.CombShard13
public import C100a.CombShard14
public import C100a.CombShard15
public import C100a.CombShard16
public import C100a.CombShard17
public import C100a.CombShard18
public import C100a.CombShard19
public import C100a.CombShard20
public import C100a.CombShard21
public import C100a.CombShard22
public import C100a.CombShard23
public import C100a.CombShard24
public import C100a.CombShard25
public import C100a.CombShard26
public import C100a.CombShard27
public import C100a.CombShard28
public import C100a.CombShard29
public import C100a.CombShard30
public import C100a.CombShard31

@[expose] public section

namespace C100a

theorem allCongChunks_ok : ∀ g ∈ allCongChunks, checkOneCongChunk g = true := by
  have h0 := List.all_eq_true.mp congChunks0_ok
  have h1 := List.all_eq_true.mp congChunks1_ok
  have h2 := List.all_eq_true.mp congChunks2_ok
  have h3 := List.all_eq_true.mp congChunks3_ok
  have h4 := List.all_eq_true.mp congChunks4_ok
  have h5 := List.all_eq_true.mp congChunks5_ok
  have h6 := List.all_eq_true.mp congChunks6_ok
  have h7 := List.all_eq_true.mp congChunks7_ok
  have h8 := List.all_eq_true.mp congChunks8_ok
  have h9 := List.all_eq_true.mp congChunks9_ok
  have h10 := List.all_eq_true.mp congChunks10_ok
  have h11 := List.all_eq_true.mp congChunks11_ok
  have h12 := List.all_eq_true.mp congChunks12_ok
  have h13 := List.all_eq_true.mp congChunks13_ok
  have h14 := List.all_eq_true.mp congChunks14_ok
  have h15 := List.all_eq_true.mp congChunks15_ok
  intro g hg
  unfold allCongChunks congShardList at hg
  rw [List.mem_flatten] at hg
  rcases hg with ⟨sh, hsh, hmem⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 g hmem
  · exact h1 g hmem
  · exact h2 g hmem
  · exact h3 g hmem
  · exact h4 g hmem
  · exact h5 g hmem
  · exact h6 g hmem
  · exact h7 g hmem
  · exact h8 g hmem
  · exact h9 g hmem
  · exact h10 g hmem
  · exact h11 g hmem
  · exact h12 g hmem
  · exact h13 g hmem
  · exact h14 g hmem
  · exact h15 g hmem

theorem allCongs_ok : ∀ c ∈ allCongs, checkOneCong c = true := by
  intro c hc
  unfold allCongs at hc
  rw [List.mem_flatten] at hc
  rcases hc with ⟨recs, hrecs, hmem⟩
  rcases List.mem_map.mp hrecs with ⟨g, hg, rfl⟩
  have hchk := List.all_eq_true.mp (allCongChunks_ok g hg) c hmem
  simp only [Bool.and_eq_true] at hchk
  exact hchk.1.1.1

theorem rawTermList_lt_max : ∀ p ∈ rawTermList, p.1 < 524288 := by
  have hv : vertTerms.all (fun p => decide (p.1 < 524288)) = true := by decide +kernel
  have hp : pairTermList.all (fun p => decide (p.1 < 524288)) = true := by decide +kernel
  intro p hmem
  unfold rawTermList at hmem
  rcases List.mem_append.mp hmem with hvp | hcong
  · rcases List.mem_append.mp hvp with hvm | hpm
    · exact of_decide_eq_true ((List.all_eq_true.mp hv) p hvm)
    · exact of_decide_eq_true ((List.all_eq_true.mp hp) p hpm)
  · unfold congTermsOf at hcong
    rw [List.mem_flatMap] at hcong
    rcases hcong with ⟨c, hc, hpc⟩
    have hs := checkOneCong_spec c (allCongs_ok c hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact hs.2.2.2.2.2.2.1
    · exact hs.2.2.2.2.2.2.2.2.1

theorem rawTermList_pos : ∀ p ∈ rawTermList, 0 < p.1 := by
  have hv : vertTerms.all (fun p => decide (0 < p.1)) = true := by decide +kernel
  have hp : pairTermList.all (fun p => decide (0 < p.1)) = true := by decide +kernel
  intro p hmem
  unfold rawTermList at hmem
  rcases List.mem_append.mp hmem with hvp | hcong
  · rcases List.mem_append.mp hvp with hvm | hpm
    · exact of_decide_eq_true ((List.all_eq_true.mp hv) p hvm)
    · exact of_decide_eq_true ((List.all_eq_true.mp hp) p hpm)
  · unfold congTermsOf at hcong
    rw [List.mem_flatMap] at hcong
    rcases hcong with ⟨c, hc, hpc⟩
    have hs := checkOneCong_spec c (allCongs_ok c hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact hs.2.2.2.2.2.1
    · exact hs.2.2.2.2.2.2.2.1

theorem allAgg_ok : ∀ b < 128, hyperBeqInt 12 (rawBucketHyper b) (aggBucketHyper b) = true := by
  intro b hb
  match b with
  | 0 => exact aggEq_0
  | 1 => exact aggEq_1
  | 2 => exact aggEq_2
  | 3 => exact aggEq_3
  | 4 => exact aggEq_4
  | 5 => exact aggEq_5
  | 6 => exact aggEq_6
  | 7 => exact aggEq_7
  | 8 => exact aggEq_8
  | 9 => exact aggEq_9
  | 10 => exact aggEq_10
  | 11 => exact aggEq_11
  | 12 => exact aggEq_12
  | 13 => exact aggEq_13
  | 14 => exact aggEq_14
  | 15 => exact aggEq_15
  | 16 => exact aggEq_16
  | 17 => exact aggEq_17
  | 18 => exact aggEq_18
  | 19 => exact aggEq_19
  | 20 => exact aggEq_20
  | 21 => exact aggEq_21
  | 22 => exact aggEq_22
  | 23 => exact aggEq_23
  | 24 => exact aggEq_24
  | 25 => exact aggEq_25
  | 26 => exact aggEq_26
  | 27 => exact aggEq_27
  | 28 => exact aggEq_28
  | 29 => exact aggEq_29
  | 30 => exact aggEq_30
  | 31 => exact aggEq_31
  | 32 => exact aggEq_32
  | 33 => exact aggEq_33
  | 34 => exact aggEq_34
  | 35 => exact aggEq_35
  | 36 => exact aggEq_36
  | 37 => exact aggEq_37
  | 38 => exact aggEq_38
  | 39 => exact aggEq_39
  | 40 => exact aggEq_40
  | 41 => exact aggEq_41
  | 42 => exact aggEq_42
  | 43 => exact aggEq_43
  | 44 => exact aggEq_44
  | 45 => exact aggEq_45
  | 46 => exact aggEq_46
  | 47 => exact aggEq_47
  | 48 => exact aggEq_48
  | 49 => exact aggEq_49
  | 50 => exact aggEq_50
  | 51 => exact aggEq_51
  | 52 => exact aggEq_52
  | 53 => exact aggEq_53
  | 54 => exact aggEq_54
  | 55 => exact aggEq_55
  | 56 => exact aggEq_56
  | 57 => exact aggEq_57
  | 58 => exact aggEq_58
  | 59 => exact aggEq_59
  | 60 => exact aggEq_60
  | 61 => exact aggEq_61
  | 62 => exact aggEq_62
  | 63 => exact aggEq_63
  | 64 => exact aggEq_64
  | 65 => exact aggEq_65
  | 66 => exact aggEq_66
  | 67 => exact aggEq_67
  | 68 => exact aggEq_68
  | 69 => exact aggEq_69
  | 70 => exact aggEq_70
  | 71 => exact aggEq_71
  | 72 => exact aggEq_72
  | 73 => exact aggEq_73
  | 74 => exact aggEq_74
  | 75 => exact aggEq_75
  | 76 => exact aggEq_76
  | 77 => exact aggEq_77
  | 78 => exact aggEq_78
  | 79 => exact aggEq_79
  | 80 => exact aggEq_80
  | 81 => exact aggEq_81
  | 82 => exact aggEq_82
  | 83 => exact aggEq_83
  | 84 => exact aggEq_84
  | 85 => exact aggEq_85
  | 86 => exact aggEq_86
  | 87 => exact aggEq_87
  | 88 => exact aggEq_88
  | 89 => exact aggEq_89
  | 90 => exact aggEq_90
  | 91 => exact aggEq_91
  | 92 => exact aggEq_92
  | 93 => exact aggEq_93
  | 94 => exact aggEq_94
  | 95 => exact aggEq_95
  | 96 => exact aggEq_96
  | 97 => exact aggEq_97
  | 98 => exact aggEq_98
  | 99 => exact aggEq_99
  | 100 => exact aggEq_100
  | 101 => exact aggEq_101
  | 102 => exact aggEq_102
  | 103 => exact aggEq_103
  | 104 => exact aggEq_104
  | 105 => exact aggEq_105
  | 106 => exact aggEq_106
  | 107 => exact aggEq_107
  | 108 => exact aggEq_108
  | 109 => exact aggEq_109
  | 110 => exact aggEq_110
  | 111 => exact aggEq_111
  | 112 => exact aggEq_112
  | 113 => exact aggEq_113
  | 114 => exact aggEq_114
  | 115 => exact aggEq_115
  | 116 => exact aggEq_116
  | 117 => exact aggEq_117
  | 118 => exact aggEq_118
  | 119 => exact aggEq_119
  | 120 => exact aggEq_120
  | 121 => exact aggEq_121
  | 122 => exact aggEq_122
  | 123 => exact aggEq_123
  | 124 => exact aggEq_124
  | 125 => exact aggEq_125
  | 126 => exact aggEq_126
  | 127 => exact aggEq_127
  | n + 128 => omega

theorem allShards_ok : ∀ hi < 128, checkShardHyper hi = true := by
  intro hi hhi
  match hi with
  | 0 => exact shardOk_0
  | 1 => exact shardOk_1
  | 2 => exact shardOk_2
  | 3 => exact shardOk_3
  | 4 => exact shardOk_4
  | 5 => exact shardOk_5
  | 6 => exact shardOk_6
  | 7 => exact shardOk_7
  | 8 => exact shardOk_8
  | 9 => exact shardOk_9
  | 10 => exact shardOk_10
  | 11 => exact shardOk_11
  | 12 => exact shardOk_12
  | 13 => exact shardOk_13
  | 14 => exact shardOk_14
  | 15 => exact shardOk_15
  | 16 => exact shardOk_16
  | 17 => exact shardOk_17
  | 18 => exact shardOk_18
  | 19 => exact shardOk_19
  | 20 => exact shardOk_20
  | 21 => exact shardOk_21
  | 22 => exact shardOk_22
  | 23 => exact shardOk_23
  | 24 => exact shardOk_24
  | 25 => exact shardOk_25
  | 26 => exact shardOk_26
  | 27 => exact shardOk_27
  | 28 => exact shardOk_28
  | 29 => exact shardOk_29
  | 30 => exact shardOk_30
  | 31 => exact shardOk_31
  | 32 => exact shardOk_32
  | 33 => exact shardOk_33
  | 34 => exact shardOk_34
  | 35 => exact shardOk_35
  | 36 => exact shardOk_36
  | 37 => exact shardOk_37
  | 38 => exact shardOk_38
  | 39 => exact shardOk_39
  | 40 => exact shardOk_40
  | 41 => exact shardOk_41
  | 42 => exact shardOk_42
  | 43 => exact shardOk_43
  | 44 => exact shardOk_44
  | 45 => exact shardOk_45
  | 46 => exact shardOk_46
  | 47 => exact shardOk_47
  | 48 => exact shardOk_48
  | 49 => exact shardOk_49
  | 50 => exact shardOk_50
  | 51 => exact shardOk_51
  | 52 => exact shardOk_52
  | 53 => exact shardOk_53
  | 54 => exact shardOk_54
  | 55 => exact shardOk_55
  | 56 => exact shardOk_56
  | 57 => exact shardOk_57
  | 58 => exact shardOk_58
  | 59 => exact shardOk_59
  | 60 => exact shardOk_60
  | 61 => exact shardOk_61
  | 62 => exact shardOk_62
  | 63 => exact shardOk_63
  | 64 => exact shardOk_64
  | 65 => exact shardOk_65
  | 66 => exact shardOk_66
  | 67 => exact shardOk_67
  | 68 => exact shardOk_68
  | 69 => exact shardOk_69
  | 70 => exact shardOk_70
  | 71 => exact shardOk_71
  | 72 => exact shardOk_72
  | 73 => exact shardOk_73
  | 74 => exact shardOk_74
  | 75 => exact shardOk_75
  | 76 => exact shardOk_76
  | 77 => exact shardOk_77
  | 78 => exact shardOk_78
  | 79 => exact shardOk_79
  | 80 => exact shardOk_80
  | 81 => exact shardOk_81
  | 82 => exact shardOk_82
  | 83 => exact shardOk_83
  | 84 => exact shardOk_84
  | 85 => exact shardOk_85
  | 86 => exact shardOk_86
  | 87 => exact shardOk_87
  | 88 => exact shardOk_88
  | 89 => exact shardOk_89
  | 90 => exact shardOk_90
  | 91 => exact shardOk_91
  | 92 => exact shardOk_92
  | 93 => exact shardOk_93
  | 94 => exact shardOk_94
  | 95 => exact shardOk_95
  | 96 => exact shardOk_96
  | 97 => exact shardOk_97
  | 98 => exact shardOk_98
  | 99 => exact shardOk_99
  | 100 => exact shardOk_100
  | 101 => exact shardOk_101
  | 102 => exact shardOk_102
  | 103 => exact shardOk_103
  | 104 => exact shardOk_104
  | 105 => exact shardOk_105
  | 106 => exact shardOk_106
  | 107 => exact shardOk_107
  | 108 => exact shardOk_108
  | 109 => exact shardOk_109
  | 110 => exact shardOk_110
  | 111 => exact shardOk_111
  | 112 => exact shardOk_112
  | 113 => exact shardOk_113
  | 114 => exact shardOk_114
  | 115 => exact shardOk_115
  | 116 => exact shardOk_116
  | 117 => exact shardOk_117
  | 118 => exact shardOk_118
  | 119 => exact shardOk_119
  | 120 => exact shardOk_120
  | 121 => exact shardOk_121
  | 122 => exact shardOk_122
  | 123 => exact shardOk_123
  | 124 => exact shardOk_124
  | 125 => exact shardOk_125
  | 126 => exact shardOk_126
  | 127 => exact shardOk_127
  | n + 128 => omega

theorem comb_master_bound (m : Nat) (hm : m < 524288)
    (hno : ∀ tm ∈ unitTriMasks, isSubmask 19 m tm = false) :
    evalTerms 19 rawTermList m ≤ bInt :=
  evalTerms_le_bInt_of_hyper allCongChunks_ok allAgg_ok allShards_ok rawTermList_lt_max m hm hno

theorem comb_accounting_ok :
    decide (vInt.sum - c0Int = eInt ∧
            aInt = c0Int + cInInt.sum ∧
            0 < aInt ∧ 0 < bInt ∧ 0 < 2 * aInt * boundNum + eInt * boundDen ∧
            aInt * boundNum * boundNum + eInt * boundNum * boundDen > bInt * boundDen * boundDen) = true := by decide +kernel

theorem pairWeights_class_ok :
    (pairWeights.all fun p =>
      decide (p.1 < 19 ∧ p.2.1 < 19 ∧ p.1 < p.2.1 ∧ p.2.2.1 < 20 ∧
              pqSqDist (coordsMoser.getD p.1 (0, 0, 0, 0)) (coordsMoser.getD p.2.1 (0, 0, 0, 0)) =
              pairClassesPQ.getD p.2.2.1 (0, 0))) = true := by decide +kernel

theorem pairWeights_sum_ok :
    ((List.range 20).all fun m =>
      decide ((pairWeights.filter (fun p => p.2.2.1 == m) |>.map (fun p => p.2.2.2)).sum =
              cInInt.getD m 0)) = true := by decide +kernel

theorem unitTris_equilateral_ok :
    (unitTris.all fun t =>
      decide (t.1 < 19 ∧ t.2.1 < 19 ∧ t.2.2 < 19 ∧
              pqSqDist (coordsMoser.getD t.1 (0, 0, 0, 0)) (coordsMoser.getD t.2.1 (0, 0, 0, 0)) = (12, 0) ∧
              pqSqDist (coordsMoser.getD t.1 (0, 0, 0, 0)) (coordsMoser.getD t.2.2 (0, 0, 0, 0)) = (12, 0) ∧
              pqSqDist (coordsMoser.getD t.2.1 (0, 0, 0, 0)) (coordsMoser.getD t.2.2 (0, 0, 0, 0)) = (12, 0))) = true := by decide +kernel

theorem distClassMat_ok :
    ((List.range 19).all fun u =>
      (List.range 19).all fun v =>
        let d := distClass u v
        let pq := pqSqDist (coordsMoser.getD u (0, 0, 0, 0)) (coordsMoser.getD v (0, 0, 0, 0))
        if u == v then decide (d = 0 ∧ pq = (0, 0))
        else decide (0 < d ∧ d ≤ 20 ∧ pq = pairClassesPQ.getD (d - 1) (0, 0))) = true := by decide +kernel

theorem pqSqDist_eq_of_distClass_eq {u v u' v' : Nat} (hu : u < 19) (hv : v < 19)
    (hu' : u' < 19) (hv' : v' < 19) (heq : distClass u v = distClass u' v') :
    pqSqDist (coordsMoser.getD u (0, 0, 0, 0)) (coordsMoser.getD v (0, 0, 0, 0)) =
    pqSqDist (coordsMoser.getD u' (0, 0, 0, 0)) (coordsMoser.getD v' (0, 0, 0, 0)) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp distClassMat_ok u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp distClassMat_ok u' (List.mem_range.mpr hu')) v' (List.mem_range.mpr hv')
  by_cases huv : u = v <;> by_cases huv' : u' = v'
  · subst huv; subst huv'
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2
    rw [h1.2, h2.2]
  · subst huv
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    have hne' : (u' == v') = false := beq_false_of_ne huv'
    simp only [hne', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    omega
  · subst huv'
    have hne : (u == v) = false := beq_false_of_ne huv
    simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    omega
  · have hne : (u == v) = false := beq_false_of_ne huv
    have hne' : (u' == v') = false := beq_false_of_ne huv'
    simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    simp only [hne', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    rw [h1.2.2, h2.2.2, heq]

end C100a
