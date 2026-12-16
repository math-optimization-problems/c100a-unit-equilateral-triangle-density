module

public import C100a.CongData15
public import C100a.AggData15
public import C100a.ProbeHelpers
import C100a.AggCheck12
import C100a.AggCheck13

@[expose] public section

namespace C100a

theorem congOk_15 : transfersW_15.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_15_0 : checkAggShard 0 transfersW_15 aggWMC_15_0 aggWMCL_15_0 = true := by decide +kernel
theorem aggShardOk_15_1 : checkAggShard 1 transfersW_15 aggWMC_15_1 aggWMCL_15_1 = true := by decide +kernel
theorem aggShardOk_15_2 : checkAggShard 2 transfersW_15 aggWMC_15_2 aggWMCL_15_2 = true := by decide +kernel

end C100a
