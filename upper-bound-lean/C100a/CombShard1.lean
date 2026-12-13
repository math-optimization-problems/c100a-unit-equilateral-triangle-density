module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem shardOk_40 : checkShardHyper 40 = true := by decide +kernel
theorem shardOk_91 : checkShardHyper 91 = true := by decide +kernel
end C100a
