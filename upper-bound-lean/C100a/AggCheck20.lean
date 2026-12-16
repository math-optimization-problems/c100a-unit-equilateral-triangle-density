module

public import C100a.CongData20
public import C100a.AggData20
public import C100a.ProbeHelpers
import C100a.AggCheck17
import C100a.AggCheck18

@[expose] public section

namespace C100a

theorem congOk_20 : transfersW_20.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_20_0 : checkAggShard 0 transfersW_20 aggWMC_20_0 aggWMCL_20_0 = true := by decide +kernel
theorem aggShardOk_20_1 : checkAggShard 1 transfersW_20 aggWMC_20_1 aggWMCL_20_1 = true := by decide +kernel
theorem aggShardOk_20_2 : checkAggShard 2 transfersW_20 aggWMC_20_2 aggWMCL_20_2 = true := by decide +kernel

end C100a
