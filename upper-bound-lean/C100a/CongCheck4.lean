module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem congChunks4_ok : checkCongChunks congChunks4 = true := by decide +kernel
end C100a
