module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_43 : checkShardHyper 43 = true := by decide +kernel
theorem shardOk_88 : checkShardHyper 88 = true := by decide +kernel
end C100a
