module

public import C100a.CongData3
public import C100a.AggData3
public import C100a.ProbeHelpers
import C100a.AggCheck0
import C100a.AggCheck1

@[expose] public section

namespace C100a

theorem congOk_3 : transfersW_3.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_3_0 : checkAggShard 0 transfersW_3 aggWMC_3_0 aggWMCL_3_0 = true := by decide +kernel
theorem aggShardOk_3_1 : checkAggShard 1 transfersW_3 aggWMC_3_1 aggWMCL_3_1 = true := by decide +kernel
theorem aggShardOk_3_2 : checkAggShard 2 transfersW_3 aggWMC_3_2 aggWMCL_3_2 = true := by decide +kernel

end C100a
