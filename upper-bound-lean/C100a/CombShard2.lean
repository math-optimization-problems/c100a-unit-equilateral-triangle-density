module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_10 : checkShardHyper 10 = true := by decide +kernel
theorem shardOk_109 : checkShardHyper 109 = true := by decide +kernel
end C100a
