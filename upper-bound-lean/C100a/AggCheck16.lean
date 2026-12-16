module

public import C100a.CongData16
public import C100a.AggData16
public import C100a.ProbeHelpers
import C100a.AggCheck13
import C100a.AggCheck14

@[expose] public section

namespace C100a

theorem congOk_16 : transfersW_16.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_16_0 : checkAggShard 0 transfersW_16 aggWMC_16_0 aggWMCL_16_0 = true := by decide +kernel
theorem aggShardOk_16_1 : checkAggShard 1 transfersW_16 aggWMC_16_1 aggWMCL_16_1 = true := by decide +kernel
theorem aggShardOk_16_2 : checkAggShard 2 transfersW_16 aggWMC_16_2 aggWMCL_16_2 = true := by decide +kernel

end C100a
