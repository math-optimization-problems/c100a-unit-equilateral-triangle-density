module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_20 : checkShardHyper 20 = true := by decide +kernel
theorem shardOk_52 : checkShardHyper 52 = true := by decide +kernel
theorem shardOk_70 : checkShardHyper 70 = true := by decide +kernel
end C100a
