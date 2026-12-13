module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_21 : checkShardHyper 21 = true := by decide +kernel
theorem shardOk_64 : checkShardHyper 64 = true := by decide +kernel
theorem shardOk_105 : checkShardHyper 105 = true := by decide +kernel
end C100a
