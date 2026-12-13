module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_1 : List (Int × Int) := [
  (933888, 950272), (950272, 958464), (958464, 962560), (962560, 966656),
  (966656, 970752), (970752, 972800), (972800, 974848), (974848, 976896),
  (976896, 977920), (977920, 978944), (978944, 979456), (979456, 979968),
  (979968, 980480)
]

theorem bochShardOk_1 : checkBochnerSegs 933888 980480 bochSegs_1 = true := by decide +kernel

end C100a
