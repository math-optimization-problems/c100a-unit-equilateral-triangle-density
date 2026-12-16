module

public import C100a.CongData22
public import C100a.AggData22
public import C100a.ProbeHelpers
import C100a.AggCheck19
import C100a.AggCheck20

@[expose] public section

namespace C100a

theorem congOk_22 : transfersW_22.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_22_0 : checkAggShard 0 transfersW_22 aggWMC_22_0 aggWMCL_22_0 = true := by decide +kernel
theorem aggShardOk_22_1 : checkAggShard 1 transfersW_22 aggWMC_22_1 aggWMCL_22_1 = true := by decide +kernel
theorem aggShardOk_22_2 : checkAggShard 2 transfersW_22 aggWMC_22_2 aggWMCL_22_2 = true := by decide +kernel

end C100a
