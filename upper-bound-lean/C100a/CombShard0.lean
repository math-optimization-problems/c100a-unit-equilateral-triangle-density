module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_24 : checkShardHyper 24 = true := by decide +kernel
theorem shardOk_107 : checkShardHyper 107 = true := by decide +kernel
end C100a
