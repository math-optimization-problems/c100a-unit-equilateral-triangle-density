module

public import C100a.CongData12
public import C100a.AggData12
public import C100a.ProbeHelpers
import C100a.AggFinalP2
import C100a.AggCheck10

@[expose] public section

namespace C100a

theorem congOk_12 : transfersW_12.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_12_0 : checkAggShard 0 transfersW_12 aggWMC_12_0 aggWMCL_12_0 = true := by decide +kernel
theorem aggShardOk_12_1 : checkAggShard 1 transfersW_12 aggWMC_12_1 aggWMCL_12_1 = true := by decide +kernel
theorem aggShardOk_12_2 : checkAggShard 2 transfersW_12 aggWMC_12_2 aggWMCL_12_2 = true := by decide +kernel

end C100a
