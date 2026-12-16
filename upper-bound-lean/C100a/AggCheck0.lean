module

public import C100a.CongData0
public import C100a.AggData0
public import C100a.ProbeHelpers
import C100a.AggCheck29
import C100a.AggCheck30

@[expose] public section

namespace C100a

theorem congOk_0 : transfersW_0.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_0_0 : checkAggShard 0 transfersW_0 aggWMC_0_0 aggWMCL_0_0 = true := by decide +kernel
theorem aggShardOk_0_1 : checkAggShard 1 transfersW_0 aggWMC_0_1 aggWMCL_0_1 = true := by decide +kernel
theorem aggShardOk_0_2 : checkAggShard 2 transfersW_0 aggWMC_0_2 aggWMCL_0_2 = true := by decide +kernel

end C100a
