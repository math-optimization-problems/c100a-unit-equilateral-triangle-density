module

public import C100a.CongData5
public import C100a.AggData5
public import C100a.ProbeHelpers
import C100a.AggCheck2
import C100a.AggCheck3

@[expose] public section

namespace C100a

theorem congOk_5 : transfersW_5.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_5_0 : checkAggShard 0 transfersW_5 aggWMC_5_0 aggWMCL_5_0 = true := by decide +kernel
theorem aggShardOk_5_1 : checkAggShard 1 transfersW_5 aggWMC_5_1 aggWMCL_5_1 = true := by decide +kernel
theorem aggShardOk_5_2 : checkAggShard 2 transfersW_5 aggWMC_5_2 aggWMCL_5_2 = true := by decide +kernel

end C100a
