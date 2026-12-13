module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_12 : List (Int × Int) := [
  (6225920, 6291456), (6291456, 6422528), (6422528, 6553600), (6553600, 6684672),
  (6684672, 6815744), (6815744, 6946816), (6946816, 7012352), (7012352, 7077888),
  (7077888, 7143424), (7143424, 7208960), (7208960, 7274496), (7274496, 7340032),
  (7340032, 7405568)
]

theorem bochShardOk_12 : checkBochnerSegs 6225920 7405568 bochSegs_12 = true := by decide +kernel

end C100a
