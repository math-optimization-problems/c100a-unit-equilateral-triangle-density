module

public import C100a.MonoDataP0
public import C100a.CapDataP0_12
public import C100a.ProbeHelpers
import C100a.SwarShardP0_21
import C100a.SwarShardP0_23

@[expose] public section

namespace C100a

theorem swarOk_P0_24 : checkSwarShard12 9 0 24 9 trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_12 (mc &&& 1023)) = true := by decide +kernel

end C100a
