module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_3 : List (Int × Int) := [
  (1007616, 1015808), (1015808, 1032192), (1032192, 1048576), (1048576, 1081344),
  (1081344, 1114112), (1114112, 1146880), (1146880, 1179648), (1179648, 1245184),
  (1245184, 1310720), (1310720, 1441792), (1441792, 1572864), (1572864, 1703936),
  (1703936, 1835008)
]

theorem bochShardOk_3 : checkBochnerSegs 1007616 1835008 bochSegs_3 = true := by decide +kernel

end C100a
