module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_26 : checkShardHyper 26 = true := by decide +kernel
theorem shardOk_96 : checkShardHyper 96 = true := by decide +kernel
theorem shardOk_97 : checkShardHyper 97 = true := by decide +kernel
end C100a
