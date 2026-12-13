module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem congChunks12_ok : checkCongChunks congChunks12 = true := by decide +kernel
end C100a
