module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_32 : checkShardHyper 32 = true := by decide +kernel
theorem shardOk_44 : checkShardHyper 44 = true := by decide +kernel
theorem shardOk_108 : checkShardHyper 108 = true := by decide +kernel
end C100a
