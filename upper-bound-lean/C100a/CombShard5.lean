module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_12 : checkShardHyper 12 = true := by decide +kernel
theorem shardOk_18 : checkShardHyper 18 = true := by decide +kernel
theorem shardOk_102 : checkShardHyper 102 = true := by decide +kernel
end C100a
