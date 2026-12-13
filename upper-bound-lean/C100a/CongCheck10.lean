module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem congChunks10_ok : checkCongChunks congChunks10 = true := by decide +kernel
end C100a
