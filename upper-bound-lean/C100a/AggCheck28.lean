module

public import C100a.CongData28
public import C100a.AggData28
public import C100a.ProbeHelpers
import C100a.AggCheck25
import C100a.AggCheck26

@[expose] public section

namespace C100a

theorem congOk_28 : transfersW_28.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_28_0 : checkAggShard 0 transfersW_28 aggWMC_28_0 aggWMCL_28_0 = true := by decide +kernel
theorem aggShardOk_28_1 : checkAggShard 1 transfersW_28 aggWMC_28_1 aggWMCL_28_1 = true := by decide +kernel
theorem aggShardOk_28_2 : checkAggShard 2 transfersW_28 aggWMC_28_2 aggWMCL_28_2 = true := by decide +kernel

end C100a
