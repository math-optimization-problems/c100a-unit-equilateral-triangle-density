module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_10 : List (Int × Int) := [
  (5242880, 5373952), (5373952, 5505024), (5505024, 5636096), (5636096, 5767168),
  (5767168, 5832704), (5832704, 5898240), (5898240, 5931008), (5931008, 5963776),
  (5963776, 5980160), (5980160, 5996544), (5996544, 6004736), (6004736, 6012928),
  (6012928, 6017024)
]

theorem bochShardOk_10 : checkBochnerSegs 5242880 6017024 bochSegs_10 = true := by decide +kernel

end C100a
