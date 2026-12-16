module

public import C100a.CongData14
public import C100a.AggData14
public import C100a.ProbeHelpers
import C100a.AggCheck11
import C100a.AggCheck12

@[expose] public section

namespace C100a

theorem congOk_14 : transfersW_14.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_14_0 : checkAggShard 0 transfersW_14 aggWMC_14_0 aggWMCL_14_0 = true := by decide +kernel
theorem aggShardOk_14_1 : checkAggShard 1 transfersW_14 aggWMC_14_1 aggWMCL_14_1 = true := by decide +kernel
theorem aggShardOk_14_2 : checkAggShard 2 transfersW_14 aggWMC_14_2 aggWMCL_14_2 = true := by decide +kernel

end C100a
