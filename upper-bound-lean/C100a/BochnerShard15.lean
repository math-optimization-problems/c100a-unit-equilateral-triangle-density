module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_15 : List (Int × Int) := [
  (8634368, 8642560), (8642560, 8650752), (8650752, 8667136), (8667136, 8683520),
  (8683520, 8716288), (8716288, 8749056), (8749056, 8781824), (8781824, 8847360),
  (8847360, 8912896), (8912896, 9043968), (9043968, 9175040), (9175040, 9306112),
  (9306112, 9371648)
]

theorem bochShardOk_15 : checkBochnerSegs 8634368 9371648 bochSegs_15 = true := by decide +kernel

end C100a
