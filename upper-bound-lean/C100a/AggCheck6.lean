module

public import C100a.CongData6
public import C100a.AggData6
public import C100a.ProbeHelpers
import C100a.AggCheck3
import C100a.AggCheck4

@[expose] public section

namespace C100a

theorem congOk_6 : transfersW_6.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_6_0 : checkAggShard 0 transfersW_6 aggWMC_6_0 aggWMCL_6_0 = true := by decide +kernel
theorem aggShardOk_6_1 : checkAggShard 1 transfersW_6 aggWMC_6_1 aggWMCL_6_1 = true := by decide +kernel
theorem aggShardOk_6_2 : checkAggShard 2 transfersW_6 aggWMC_6_2 aggWMCL_6_2 = true := by decide +kernel

end C100a
