module

public import C100a.CongData13
public import C100a.AggData13
public import C100a.ProbeHelpers
import C100a.AggCheck10
import C100a.AggCheck11

@[expose] public section

namespace C100a

theorem congOk_13 : transfersW_13.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_13_0 : checkAggShard 0 transfersW_13 aggWMC_13_0 aggWMCL_13_0 = true := by decide +kernel
theorem aggShardOk_13_1 : checkAggShard 1 transfersW_13 aggWMC_13_1 aggWMCL_13_1 = true := by decide +kernel
theorem aggShardOk_13_2 : checkAggShard 2 transfersW_13 aggWMC_13_2 aggWMCL_13_2 = true := by decide +kernel

end C100a
