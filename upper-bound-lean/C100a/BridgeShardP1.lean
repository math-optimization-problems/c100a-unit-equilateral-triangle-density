module

public import C100a.MonoDataP1
public import C100a.CapDataP1
public import C100a.ProbeHelpers
import C100a.BridgeShardP0_7
import C100a.BridgeShardP2_0

@[expose] public section

namespace C100a

theorem bridgeOk_P1 : checkBridgeShard 6 hMask6 rMask6 ttbMask6 bh6List trisCP1 symCP1 c2l1P1 lrTrisP1 17236176413 mCWMP1 capP1 0 1024 = true := by decide +kernel

end C100a
