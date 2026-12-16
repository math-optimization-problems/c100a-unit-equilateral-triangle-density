module

public import C100a.MonoDataP0
public import C100a.CapDataP0_10
public import C100a.ProbeHelpers
import C100a.SwarShardP0_17
import C100a.SwarShardP0_16

@[expose] public section

namespace C100a

theorem swarOk_P0_20 : checkSwarShard12 9 0 20 9 trisCP0 c2l1P0 c1l2P0 l3P0 mCLWMP0 (fun mc => capP0_10 (mc &&& 1023)) = true := by decide +kernel

end C100a
