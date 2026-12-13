module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_4 : List (Int × Int) := [
  (1835008, 1966080), (1966080, 2031616), (2031616, 2097152), (2097152, 2162688),
  (2162688, 2228224), (2228224, 2359296), (2359296, 2490368), (2490368, 2555904),
  (2555904, 2621440), (2621440, 2654208), (2654208, 2686976), (2686976, 2703360),
  (2703360, 2719744)
]

theorem bochShardOk_4 : checkBochnerSegs 1835008 2719744 bochSegs_4 = true := by decide +kernel

end C100a
