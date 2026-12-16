module

public import C100a.MonoDataP1
public import C100a.CapDataP1
public import C100a.ProbeHelpers
import C100a.SwarShardP0_9
import C100a.SwarShardP0_8

@[expose] public section

namespace C100a

theorem swarOk_P1_10 : checkSwarShard12 6 3 10 6 trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 = true := by decide +kernel

end C100a
