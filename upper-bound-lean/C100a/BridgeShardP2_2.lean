module

public import C100a.MonoDataP2
public import C100a.CapDataP2
public import C100a.ProbeHelpers
import C100a.BridgeShardP0_29
import C100a.BridgeShardP0_31

@[expose] public section

namespace C100a

theorem bridgeOk_P2_2 : checkBridgeShard 11 hMask11 rMask11 ttbMask11 bh11List trisCP2 symCP2 c2l1P2 lrTrisP2 15927889872 mCWMP2 capP2 16 8 = true := by decide +kernel

end C100a
