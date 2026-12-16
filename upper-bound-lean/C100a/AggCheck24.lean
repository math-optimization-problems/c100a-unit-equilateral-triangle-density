module

public import C100a.CongData24
public import C100a.AggData24
public import C100a.ProbeHelpers
import C100a.AggCheck21
import C100a.AggCheck22

@[expose] public section

namespace C100a

theorem congOk_24 : transfersW_24.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_24_0 : checkAggShard 0 transfersW_24 aggWMC_24_0 aggWMCL_24_0 = true := by decide +kernel
theorem aggShardOk_24_1 : checkAggShard 1 transfersW_24 aggWMC_24_1 aggWMCL_24_1 = true := by decide +kernel
theorem aggShardOk_24_2 : checkAggShard 2 transfersW_24 aggWMC_24_2 aggWMCL_24_2 = true := by decide +kernel

end C100a
