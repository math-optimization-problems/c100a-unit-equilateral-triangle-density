module

public import C100a.CongData21
public import C100a.AggData21
public import C100a.ProbeHelpers
import C100a.AggCheck18
import C100a.AggCheck19

@[expose] public section

namespace C100a

theorem congOk_21 : transfersW_21.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_21_0 : checkAggShard 0 transfersW_21 aggWMC_21_0 aggWMCL_21_0 = true := by decide +kernel
theorem aggShardOk_21_1 : checkAggShard 1 transfersW_21 aggWMC_21_1 aggWMCL_21_1 = true := by decide +kernel
theorem aggShardOk_21_2 : checkAggShard 2 transfersW_21 aggWMC_21_2 aggWMCL_21_2 = true := by decide +kernel

end C100a
