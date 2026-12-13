module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem congChunks1_ok : checkCongChunks congChunks1 = true := by decide +kernel
end C100a
