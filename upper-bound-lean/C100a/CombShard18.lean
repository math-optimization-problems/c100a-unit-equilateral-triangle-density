module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_9 : checkShardHyper 9 = true := by decide +kernel
theorem shardOk_45 : checkShardHyper 45 = true := by decide +kernel
theorem shardOk_84 : checkShardHyper 84 = true := by decide +kernel
end C100a
