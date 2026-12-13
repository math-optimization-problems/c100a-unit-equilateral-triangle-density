module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_60 : checkShardHyper 60 = true := by decide +kernel
theorem shardOk_73 : checkShardHyper 73 = true := by decide +kernel
end C100a
