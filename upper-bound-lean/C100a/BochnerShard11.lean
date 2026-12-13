module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_11 : List (Int × Int) := [
  (6017024, 6021120), (6021120, 6025216), (6025216, 6029312), (6029312, 6033408),
  (6033408, 6037504), (6037504, 6045696), (6045696, 6053888), (6053888, 6062080),
  (6062080, 6078464), (6078464, 6094848), (6094848, 6127616), (6127616, 6160384),
  (6160384, 6225920)
]

theorem bochShardOk_11 : checkBochnerSegs 6017024 6225920 bochSegs_11 = true := by decide +kernel

end C100a
