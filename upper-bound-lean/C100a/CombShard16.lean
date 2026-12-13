module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_75 : checkShardHyper 75 = true := by decide +kernel
theorem shardOk_104 : checkShardHyper 104 = true := by decide +kernel
end C100a
