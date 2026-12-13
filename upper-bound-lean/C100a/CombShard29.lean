module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_33 : checkShardHyper 33 = true := by decide +kernel
theorem shardOk_82 : checkShardHyper 82 = true := by decide +kernel
theorem shardOk_98 : checkShardHyper 98 = true := by decide +kernel
end C100a
