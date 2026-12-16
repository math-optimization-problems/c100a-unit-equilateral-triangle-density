module

public import C100a.CongData19
public import C100a.AggData19
public import C100a.ProbeHelpers
import C100a.AggCheck16
import C100a.AggCheck17

@[expose] public section

namespace C100a

theorem congOk_19 : transfersW_19.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_19_0 : checkAggShard 0 transfersW_19 aggWMC_19_0 aggWMCL_19_0 = true := by decide +kernel
theorem aggShardOk_19_1 : checkAggShard 1 transfersW_19 aggWMC_19_1 aggWMCL_19_1 = true := by decide +kernel
theorem aggShardOk_19_2 : checkAggShard 2 transfersW_19 aggWMC_19_2 aggWMCL_19_2 = true := by decide +kernel

end C100a
