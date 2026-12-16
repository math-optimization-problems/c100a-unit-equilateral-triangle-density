module

public import C100a.CongData9
public import C100a.AggData9
public import C100a.ProbeHelpers
import C100a.AggCheck6
import C100a.AggCheck7

@[expose] public section

namespace C100a

theorem congOk_9 : transfersW_9.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_9_0 : checkAggShard 0 transfersW_9 aggWMC_9_0 aggWMCL_9_0 = true := by decide +kernel
theorem aggShardOk_9_1 : checkAggShard 1 transfersW_9 aggWMC_9_1 aggWMCL_9_1 = true := by decide +kernel
theorem aggShardOk_9_2 : checkAggShard 2 transfersW_9 aggWMC_9_2 aggWMCL_9_2 = true := by decide +kernel

end C100a
