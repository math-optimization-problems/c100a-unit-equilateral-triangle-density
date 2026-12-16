module

public import C100a.CongData11
public import C100a.AggData11
public import C100a.ProbeHelpers
import C100a.AggFinalP1
import C100a.AggFinalP2

@[expose] public section

namespace C100a

theorem congOk_11 : transfersW_11.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_11_0 : checkAggShard 0 transfersW_11 aggWMC_11_0 aggWMCL_11_0 = true := by decide +kernel
theorem aggShardOk_11_1 : checkAggShard 1 transfersW_11 aggWMC_11_1 aggWMCL_11_1 = true := by decide +kernel
theorem aggShardOk_11_2 : checkAggShard 2 transfersW_11 aggWMC_11_2 aggWMCL_11_2 = true := by decide +kernel

end C100a
