module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_19 : checkShardHyper 19 = true := by decide +kernel
theorem shardOk_72 : checkShardHyper 72 = true := by decide +kernel
theorem shardOk_89 : checkShardHyper 89 = true := by decide +kernel
end C100a
