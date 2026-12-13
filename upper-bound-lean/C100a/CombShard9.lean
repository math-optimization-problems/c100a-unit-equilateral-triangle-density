module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_76 : checkShardHyper 76 = true := by decide +kernel
theorem shardOk_106 : checkShardHyper 106 = true := by decide +kernel
end C100a
