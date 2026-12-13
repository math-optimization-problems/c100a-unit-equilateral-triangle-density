module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_17 : checkShardHyper 17 = true := by decide +kernel
theorem shardOk_37 : checkShardHyper 37 = true := by decide +kernel
theorem shardOk_77 : checkShardHyper 77 = true := by decide +kernel
end C100a
