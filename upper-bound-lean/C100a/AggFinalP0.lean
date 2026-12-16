module

public import C100a.ProbeCoords
public import C100a.MonoDataP0
public import C100a.AggMid0
public import C100a.AggMid1
public import C100a.AggMid2
public import C100a.AggMid3
public import C100a.AggMid4
public import C100a.AggMid5
public import C100a.AggMid6
public import C100a.AggMid7
import C100a.CongData2
import C100a.CongData21

@[expose] public section

namespace C100a

theorem aggFinalOk_P0 : checkWMSum [spWMC_P0, midWMC_0_0, midWMC_1_0, midWMC_2_0, midWMC_3_0, midWMC_4_0, midWMC_5_0, midWMC_6_0, midWMC_7_0] mCWMP0 = true ∧ checkWMSum [spWMCL_P0, midWMCL_0_0, midWMCL_1_0, midWMCL_2_0, midWMCL_3_0, midWMCL_4_0, midWMCL_5_0, midWMCL_6_0, midWMCL_7_0] mCLWMP0 = true := by decide +kernel

end C100a
