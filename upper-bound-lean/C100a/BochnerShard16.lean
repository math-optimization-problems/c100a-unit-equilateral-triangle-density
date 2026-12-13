module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_16 : List (Int × Int) := [
  (9371648, 9437184), (9437184, 9469952), (9469952, 9502720), (9502720, 9535488),
  (9535488, 9551872), (9551872, 9568256), (9568256, 9576448), (9576448, 9584640),
  (9584640, 9592832), (9592832, 9596928), (9596928, 9601024), (9601024, 9605120),
  (9605120, 9609216)
]

theorem bochShardOk_16 : checkBochnerSegs 9371648 9609216 bochSegs_16 = true := by decide +kernel

end C100a
