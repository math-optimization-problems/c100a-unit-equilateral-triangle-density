module

public import C100a.CongData1
public import C100a.AggData1
public import C100a.ProbeHelpers
import C100a.AggCheck30
import C100a.AggCheck31

@[expose] public section

namespace C100a

theorem congOk_1 : transfersW_1.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_1_0 : checkAggShard 0 transfersW_1 aggWMC_1_0 aggWMCL_1_0 = true := by decide +kernel
theorem aggShardOk_1_1 : checkAggShard 1 transfersW_1 aggWMC_1_1 aggWMCL_1_1 = true := by decide +kernel
theorem aggShardOk_1_2 : checkAggShard 2 transfersW_1 aggWMC_1_2 aggWMCL_1_2 = true := by decide +kernel

end C100a
