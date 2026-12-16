module

public import C100a.CongData8
public import C100a.AggData8
public import C100a.ProbeHelpers
import C100a.AggCheck5
import C100a.AggCheck6

@[expose] public section

namespace C100a

theorem congOk_8 : transfersW_8.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_8_0 : checkAggShard 0 transfersW_8 aggWMC_8_0 aggWMCL_8_0 = true := by decide +kernel
theorem aggShardOk_8_1 : checkAggShard 1 transfersW_8 aggWMC_8_1 aggWMCL_8_1 = true := by decide +kernel
theorem aggShardOk_8_2 : checkAggShard 2 transfersW_8 aggWMC_8_2 aggWMCL_8_2 = true := by decide +kernel

end C100a
