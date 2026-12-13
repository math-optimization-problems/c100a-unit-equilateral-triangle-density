module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_4 : checkShardHyper 4 = true := by decide +kernel
theorem shardOk_11 : checkShardHyper 11 = true := by decide +kernel
theorem shardOk_85 : checkShardHyper 85 = true := by decide +kernel
end C100a
