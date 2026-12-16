module

public import C100a.CongData25
public import C100a.AggData25
public import C100a.ProbeHelpers
import C100a.AggCheck22
import C100a.AggCheck23

@[expose] public section

namespace C100a

theorem congOk_25 : transfersW_25.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_25_0 : checkAggShard 0 transfersW_25 aggWMC_25_0 aggWMCL_25_0 = true := by decide +kernel
theorem aggShardOk_25_1 : checkAggShard 1 transfersW_25 aggWMC_25_1 aggWMCL_25_1 = true := by decide +kernel
theorem aggShardOk_25_2 : checkAggShard 2 transfersW_25 aggWMC_25_2 aggWMCL_25_2 = true := by decide +kernel

end C100a
