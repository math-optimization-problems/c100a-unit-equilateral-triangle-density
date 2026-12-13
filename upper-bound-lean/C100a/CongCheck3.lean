module
public import C100a.CombCore
@[expose] public section
namespace C100a
theorem congChunks3_ok : checkCongChunks congChunks3 = true := by decide +kernel
end C100a
