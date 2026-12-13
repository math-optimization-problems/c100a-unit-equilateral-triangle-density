module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_50 : checkShardHyper 50 = true := by decide +kernel
theorem shardOk_65 : checkShardHyper 65 = true := by decide +kernel
theorem shardOk_100 : checkShardHyper 100 = true := by decide +kernel
end C100a
