module

public import C100a.CongData23
public import C100a.AggData23
public import C100a.ProbeHelpers
import C100a.AggCheck20
import C100a.AggCheck21

@[expose] public section

namespace C100a

theorem congOk_23 : transfersW_23.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_23_0 : checkAggShard 0 transfersW_23 aggWMC_23_0 aggWMCL_23_0 = true := by decide +kernel
theorem aggShardOk_23_1 : checkAggShard 1 transfersW_23 aggWMC_23_1 aggWMCL_23_1 = true := by decide +kernel
theorem aggShardOk_23_2 : checkAggShard 2 transfersW_23 aggWMC_23_2 aggWMCL_23_2 = true := by decide +kernel

end C100a
