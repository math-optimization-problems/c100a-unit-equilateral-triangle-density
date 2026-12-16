module

public import C100a.CongData18
public import C100a.AggData18
public import C100a.ProbeHelpers
import C100a.AggCheck15
import C100a.AggCheck16

@[expose] public section

namespace C100a

theorem congOk_18 : transfersW_18.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_18_0 : checkAggShard 0 transfersW_18 aggWMC_18_0 aggWMCL_18_0 = true := by decide +kernel
theorem aggShardOk_18_1 : checkAggShard 1 transfersW_18 aggWMC_18_1 aggWMCL_18_1 = true := by decide +kernel
theorem aggShardOk_18_2 : checkAggShard 2 transfersW_18 aggWMC_18_2 aggWMCL_18_2 = true := by decide +kernel

end C100a
