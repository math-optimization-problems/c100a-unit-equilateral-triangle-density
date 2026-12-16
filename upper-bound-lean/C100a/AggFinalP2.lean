module

public import C100a.ProbeCoords
public import C100a.MonoDataP2
public import C100a.AggMid0
public import C100a.AggMid1
public import C100a.AggMid2
public import C100a.AggMid3
public import C100a.AggMid4
public import C100a.AggMid5
public import C100a.AggMid6
public import C100a.AggMid7
import C100a.CongData4
import C100a.AggFinalP1

@[expose] public section

namespace C100a

theorem aggFinalOk_P2 : checkWMSum [spWMC_P2, midWMC_0_2, midWMC_1_2, midWMC_2_2, midWMC_3_2, midWMC_4_2, midWMC_5_2, midWMC_6_2, midWMC_7_2] mCWMP2 = true ∧ checkWMSum [spWMCL_P2, midWMCL_0_2, midWMCL_1_2, midWMCL_2_2, midWMCL_3_2, midWMCL_4_2, midWMCL_5_2, midWMCL_6_2, midWMCL_7_2] mCLWMP2 = true := by decide +kernel

end C100a
