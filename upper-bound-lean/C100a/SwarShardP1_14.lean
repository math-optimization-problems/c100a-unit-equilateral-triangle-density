module

public import C100a.MonoDataP1
public import C100a.CapDataP1
public import C100a.ProbeHelpers
import C100a.SwarShardP1_11
import C100a.SwarShardP1_13

@[expose] public section

namespace C100a

theorem swarOk_P1_14 : checkSwarShard12 6 3 14 6 trisCP1 c2l1P1 c1l2P1 l3P1 mCLWMP1 capP1 = true := by decide +kernel

end C100a
