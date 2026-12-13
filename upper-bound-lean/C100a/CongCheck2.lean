module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem congChunks2_ok : checkCongChunks congChunks2 = true := by decide +kernel
end C100a
