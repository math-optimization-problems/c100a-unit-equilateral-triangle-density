module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_36 : checkShardHyper 36 = true := by decide +kernel
theorem shardOk_93 : checkShardHyper 93 = true := by decide +kernel
end C100a
