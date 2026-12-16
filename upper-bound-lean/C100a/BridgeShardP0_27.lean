module

public import C100a.MonoDataP0
public import C100a.CapDataP0
public import C100a.ProbeHelpers
import C100a.BridgeShardP0_24
import C100a.BridgeShardP0_23

@[expose] public section

namespace C100a

theorem bridgeOk_P0_27 : checkBridgeShard 9 hMask9 rMask9 ttbMask9 bh9List trisCP0 symCP0 c2l1P0 lrTrisP0 17302638979 mCWMP0 capP0 13824 512 = true := by decide +kernel

end C100a
