module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_6 : List (Int × Int) := [
  (2785280, 2801664), (2801664, 2818048), (2818048, 2850816), (2850816, 2883584),
  (2883584, 2949120), (2949120, 3014656), (3014656, 3145728), (3145728, 3276800),
  (3276800, 3407872), (3407872, 3538944), (3538944, 3604480), (3604480, 3670016),
  (3670016, 3801088)
]

theorem bochShardOk_6 : checkBochnerSegs 2785280 3801088 bochSegs_6 = true := by decide +kernel

end C100a
