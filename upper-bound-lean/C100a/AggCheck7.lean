module

public import C100a.CongData7
public import C100a.AggData7
public import C100a.ProbeHelpers
import C100a.AggCheck4
import C100a.AggCheck5

@[expose] public section

namespace C100a

theorem congOk_7 : transfersW_7.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_7_0 : checkAggShard 0 transfersW_7 aggWMC_7_0 aggWMCL_7_0 = true := by decide +kernel
theorem aggShardOk_7_1 : checkAggShard 1 transfersW_7 aggWMC_7_1 aggWMCL_7_1 = true := by decide +kernel
theorem aggShardOk_7_2 : checkAggShard 2 transfersW_7 aggWMC_7_2 aggWMCL_7_2 = true := by decide +kernel

end C100a
