module

public import C100a.CongData31
public import C100a.AggData31
public import C100a.ProbeHelpers
import C100a.AggCheck28
import C100a.AggCheck29

@[expose] public section

namespace C100a

theorem congOk_31 : transfersW_31.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_31_0 : checkAggShard 0 transfersW_31 aggWMC_31_0 aggWMCL_31_0 = true := by decide +kernel
theorem aggShardOk_31_1 : checkAggShard 1 transfersW_31 aggWMC_31_1 aggWMCL_31_1 = true := by decide +kernel
theorem aggShardOk_31_2 : checkAggShard 2 transfersW_31 aggWMC_31_2 aggWMCL_31_2 = true := by decide +kernel

end C100a
