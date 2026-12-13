module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_2 : checkShardHyper 2 = true := by decide +kernel
theorem shardOk_28 : checkShardHyper 28 = true := by decide +kernel
theorem shardOk_92 : checkShardHyper 92 = true := by decide +kernel
end C100a
