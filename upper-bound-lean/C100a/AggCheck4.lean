module

public import C100a.CongData4
public import C100a.AggData4
public import C100a.ProbeHelpers
import C100a.AggCheck1
import C100a.AggCheck2

@[expose] public section

namespace C100a

theorem congOk_4 : transfersW_4.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_4_0 : checkAggShard 0 transfersW_4 aggWMC_4_0 aggWMCL_4_0 = true := by decide +kernel
theorem aggShardOk_4_1 : checkAggShard 1 transfersW_4 aggWMC_4_1 aggWMCL_4_1 = true := by decide +kernel
theorem aggShardOk_4_2 : checkAggShard 2 transfersW_4 aggWMC_4_2 aggWMCL_4_2 = true := by decide +kernel

end C100a
