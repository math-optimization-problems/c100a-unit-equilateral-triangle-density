module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_48 : checkShardHyper 48 = true := by decide +kernel
theorem shardOk_54 : checkShardHyper 54 = true := by decide +kernel
end C100a
