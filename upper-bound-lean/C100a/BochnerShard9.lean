module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_9 : List (Int × Int) := [
  (4579328, 4587520), (4587520, 4595712), (4595712, 4603904), (4603904, 4620288),
  (4620288, 4636672), (4636672, 4653056), (4653056, 4685824), (4685824, 4718592),
  (4718592, 4784128), (4784128, 4849664), (4849664, 4980736), (4980736, 5111808),
  (5111808, 5242880)
]

theorem bochShardOk_9 : checkBochnerSegs 4579328 5242880 bochSegs_9 = true := by decide +kernel

end C100a
