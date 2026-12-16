module

public import C100a.CongData26
public import C100a.AggData26
public import C100a.ProbeHelpers
import C100a.AggCheck23
import C100a.AggCheck24

@[expose] public section

namespace C100a

theorem congOk_26 : transfersW_26.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_26_0 : checkAggShard 0 transfersW_26 aggWMC_26_0 aggWMCL_26_0 = true := by decide +kernel
theorem aggShardOk_26_1 : checkAggShard 1 transfersW_26 aggWMC_26_1 aggWMCL_26_1 = true := by decide +kernel
theorem aggShardOk_26_2 : checkAggShard 2 transfersW_26 aggWMC_26_2 aggWMCL_26_2 = true := by decide +kernel

end C100a
