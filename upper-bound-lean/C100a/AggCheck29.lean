module

public import C100a.CongData29
public import C100a.AggData29
public import C100a.ProbeHelpers
import C100a.AggCheck26
import C100a.AggCheck27

@[expose] public section

namespace C100a

theorem congOk_29 : transfersW_29.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_29_0 : checkAggShard 0 transfersW_29 aggWMC_29_0 aggWMCL_29_0 = true := by decide +kernel
theorem aggShardOk_29_1 : checkAggShard 1 transfersW_29 aggWMC_29_1 aggWMCL_29_1 = true := by decide +kernel
theorem aggShardOk_29_2 : checkAggShard 2 transfersW_29 aggWMC_29_2 aggWMCL_29_2 = true := by decide +kernel

end C100a
