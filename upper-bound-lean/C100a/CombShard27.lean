module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_3 : checkShardHyper 3 = true := by decide +kernel
theorem shardOk_22 : checkShardHyper 22 = true := by decide +kernel
theorem shardOk_74 : checkShardHyper 74 = true := by decide +kernel
end C100a
