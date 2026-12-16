module

public import C100a.CongData30
public import C100a.AggData30
public import C100a.ProbeHelpers
import C100a.AggCheck27
import C100a.AggCheck28

@[expose] public section

namespace C100a

theorem congOk_30 : transfersW_30.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_30_0 : checkAggShard 0 transfersW_30 aggWMC_30_0 aggWMCL_30_0 = true := by decide +kernel
theorem aggShardOk_30_1 : checkAggShard 1 transfersW_30 aggWMC_30_1 aggWMCL_30_1 = true := by decide +kernel
theorem aggShardOk_30_2 : checkAggShard 2 transfersW_30 aggWMC_30_2 aggWMCL_30_2 = true := by decide +kernel

end C100a
