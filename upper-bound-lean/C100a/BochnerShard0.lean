module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_0 : List (Int × Int) := [
  (0, 16384), (16384, 32768), (32768, 65536), (65536, 131072),
  (131072, 262144), (262144, 524288), (524288, 655360), (655360, 720896),
  (720896, 786432), (786432, 851968), (851968, 884736), (884736, 917504),
  (917504, 933888)
]

theorem bochShardOk_0 : checkBochnerSegs 0 933888 bochSegs_0 = true := by decide +kernel

end C100a
