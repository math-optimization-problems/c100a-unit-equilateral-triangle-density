module

public import C100a.CongData10
public import C100a.AggData10
public import C100a.ProbeHelpers
import C100a.CongData21
import C100a.AggFinalP0

@[expose] public section

namespace C100a

theorem congOk_10 : transfersW_10.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_10_0 : checkAggShard 0 transfersW_10 aggWMC_10_0 aggWMCL_10_0 = true := by decide +kernel
theorem aggShardOk_10_1 : checkAggShard 1 transfersW_10 aggWMC_10_1 aggWMCL_10_1 = true := by decide +kernel
theorem aggShardOk_10_2 : checkAggShard 2 transfersW_10 aggWMC_10_2 aggWMCL_10_2 = true := by decide +kernel

end C100a
