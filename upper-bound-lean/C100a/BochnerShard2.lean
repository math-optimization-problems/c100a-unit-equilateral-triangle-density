module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_2 : List (Int × Int) := [
  (980480, 980992), (980992, 981504), (981504, 982016), (982016, 982528),
  (982528, 983040), (983040, 984064), (984064, 985088), (985088, 987136),
  (987136, 989184), (989184, 991232), (991232, 995328), (995328, 999424),
  (999424, 1007616)
]

theorem bochShardOk_2 : checkBochnerSegs 980480 1007616 bochSegs_2 = true := by decide +kernel

end C100a
