module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_5 : checkShardHyper 5 = true := by decide +kernel
theorem shardOk_6 : checkShardHyper 6 = true := by decide +kernel
theorem shardOk_58 : checkShardHyper 58 = true := by decide +kernel
end C100a
