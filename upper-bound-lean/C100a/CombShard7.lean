module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_34 : checkShardHyper 34 = true := by decide +kernel
theorem shardOk_68 : checkShardHyper 68 = true := by decide +kernel
theorem shardOk_99 : checkShardHyper 99 = true := by decide +kernel
end C100a
