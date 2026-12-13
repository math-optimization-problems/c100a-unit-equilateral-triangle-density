module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_14 : List (Int × Int) := [
  (8486912, 8519680), (8519680, 8552448), (8552448, 8568832), (8568832, 8585216),
  (8585216, 8593408), (8593408, 8601600), (8601600, 8609792), (8609792, 8613888),
  (8613888, 8617984), (8617984, 8622080), (8622080, 8626176), (8626176, 8630272),
  (8630272, 8634368)
]

theorem bochShardOk_14 : checkBochnerSegs 8486912 8634368 bochSegs_14 = true := by decide +kernel

end C100a
