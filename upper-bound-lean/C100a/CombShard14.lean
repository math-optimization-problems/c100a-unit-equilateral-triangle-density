module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_8 : checkShardHyper 8 = true := by decide +kernel
theorem shardOk_41 : checkShardHyper 41 = true := by decide +kernel
theorem shardOk_83 : checkShardHyper 83 = true := by decide +kernel
end C100a
