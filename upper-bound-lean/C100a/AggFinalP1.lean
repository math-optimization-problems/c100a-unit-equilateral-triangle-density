module

public import C100a.ProbeCoords
public import C100a.MonoDataP1
public import C100a.AggMid0
public import C100a.AggMid1
public import C100a.AggMid2
public import C100a.AggMid3
public import C100a.AggMid4
public import C100a.AggMid5
public import C100a.AggMid6
public import C100a.AggMid7
import C100a.AggFinalP0
import C100a.CongData4

@[expose] public section

namespace C100a

theorem aggFinalOk_P1 : checkWMSum [spWMC_P1, midWMC_0_1, midWMC_1_1, midWMC_2_1, midWMC_3_1, midWMC_4_1, midWMC_5_1, midWMC_6_1, midWMC_7_1] mCWMP1 = true ∧ checkWMSum [spWMCL_P1, midWMCL_0_1, midWMCL_1_1, midWMCL_2_1, midWMCL_3_1, midWMCL_4_1, midWMCL_5_1, midWMCL_6_1, midWMCL_7_1] mCLWMP1 = true := by decide +kernel

end C100a
