module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_35 : checkShardHyper 35 = true := by decide +kernel
theorem shardOk_42 : checkShardHyper 42 = true := by decide +kernel
theorem shardOk_66 : checkShardHyper 66 = true := by decide +kernel
end C100a
