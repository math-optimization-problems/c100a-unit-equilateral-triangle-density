module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_25 : checkShardHyper 25 = true := by decide +kernel
theorem shardOk_86 : checkShardHyper 86 = true := by decide +kernel
end C100a
