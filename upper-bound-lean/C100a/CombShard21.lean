module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_16 : checkShardHyper 16 = true := by decide +kernel
theorem shardOk_29 : checkShardHyper 29 = true := by decide +kernel
theorem shardOk_56 : checkShardHyper 56 = true := by decide +kernel
end C100a
