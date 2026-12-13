module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_1 : checkShardHyper 1 = true := by decide +kernel
theorem shardOk_27 : checkShardHyper 27 = true := by decide +kernel
theorem shardOk_81 : checkShardHyper 81 = true := by decide +kernel
end C100a
