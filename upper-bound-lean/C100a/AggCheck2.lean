module

public import C100a.CongData2
public import C100a.AggData2
public import C100a.ProbeHelpers
import C100a.AggCheck31
import C100a.AggCheck0

@[expose] public section

namespace C100a

theorem congOk_2 : transfersW_2.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_2_0 : checkAggShard 0 transfersW_2 aggWMC_2_0 aggWMCL_2_0 = true := by decide +kernel
theorem aggShardOk_2_1 : checkAggShard 1 transfersW_2 aggWMC_2_1 aggWMCL_2_1 = true := by decide +kernel
theorem aggShardOk_2_2 : checkAggShard 2 transfersW_2 aggWMC_2_2 aggWMCL_2_2 = true := by decide +kernel

end C100a
