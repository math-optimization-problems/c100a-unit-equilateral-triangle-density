module

public import C100a.CongData17
public import C100a.AggData17
public import C100a.ProbeHelpers
import C100a.AggCheck14
import C100a.AggCheck15

@[expose] public section

namespace C100a

theorem congOk_17 : transfersW_17.all checkOneTrW = true := by decide +kernel
theorem aggShardOk_17_0 : checkAggShard 0 transfersW_17 aggWMC_17_0 aggWMCL_17_0 = true := by decide +kernel
theorem aggShardOk_17_1 : checkAggShard 1 transfersW_17 aggWMC_17_1 aggWMCL_17_1 = true := by decide +kernel
theorem aggShardOk_17_2 : checkAggShard 2 transfersW_17 aggWMC_17_2 aggWMCL_17_2 = true := by decide +kernel

end C100a
