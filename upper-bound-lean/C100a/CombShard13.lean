module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_0 : checkShardHyper 0 = true := by decide +kernel
theorem shardOk_69 : checkShardHyper 69 = true := by decide +kernel
theorem shardOk_101 : checkShardHyper 101 = true := by decide +kernel
end C100a
