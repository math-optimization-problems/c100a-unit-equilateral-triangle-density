module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_5 : List (Int × Int) := [
  (2719744, 2727936), (2727936, 2736128), (2736128, 2744320), (2744320, 2748416),
  (2748416, 2752512), (2752512, 2754560), (2754560, 2756608), (2756608, 2758656),
  (2758656, 2760704), (2760704, 2764800), (2764800, 2768896), (2768896, 2777088),
  (2777088, 2785280)
]

theorem bochShardOk_5 : checkBochnerSegs 2719744 2785280 bochSegs_5 = true := by decide +kernel

end C100a
