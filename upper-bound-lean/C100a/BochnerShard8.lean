module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_8 : List (Int × Int) := [
  (4505600, 4513792), (4513792, 4521984), (4521984, 4530176), (4530176, 4538368),
  (4538368, 4542464), (4542464, 4546560), (4546560, 4550656), (4550656, 4554752),
  (4554752, 4558848), (4558848, 4562944), (4562944, 4567040), (4567040, 4571136),
  (4571136, 4579328)
]

theorem bochShardOk_8 : checkBochnerSegs 4505600 4579328 bochSegs_8 = true := by decide +kernel

end C100a
