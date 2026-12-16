module

public import C100a.CongData27
public import C100a.AggData27
public import C100a.ProbeHelpers
import C100a.AggCheck24
import C100a.AggCheck25

@[expose] public section

namespace C100a

theorem congOk_27 : transfersW_27.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_27_0 : checkAggShard 0 transfersW_27 aggWMC_27_0 aggWMCL_27_0 = true := by decide +kernel
theorem aggShardOk_27_1 : checkAggShard 1 transfersW_27 aggWMC_27_1 aggWMCL_27_1 = true := by decide +kernel
theorem aggShardOk_27_2 : checkAggShard 2 transfersW_27 aggWMC_27_2 aggWMCL_27_2 = true := by decide +kernel

end C100a
