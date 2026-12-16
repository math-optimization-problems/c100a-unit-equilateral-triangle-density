module

public import C100a.MonoDataP2
public import C100a.CapDataP2
public import C100a.ProbeHelpers
import C100a.SwarShardP1_9
import C100a.SwarShardP2_1

@[expose] public section

namespace C100a

theorem swarOk_P2_2 : checkSwarShard12 3 5 2 11 trisCP2 c2l1P2 c1l2P2 l3P2 mCLWMP2 capP2 = true := by decide +kernel

end C100a
