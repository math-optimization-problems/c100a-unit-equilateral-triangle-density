module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_7 : List (Int × Int) := [
  (3801088, 3932160), (3932160, 3997696), (3997696, 4063232), (4063232, 4128768),
  (4128768, 4194304), (4194304, 4259840), (4259840, 4325376), (4325376, 4390912),
  (4390912, 4423680), (4423680, 4456448), (4456448, 4472832), (4472832, 4489216),
  (4489216, 4505600)
]

theorem bochShardOk_7 : checkBochnerSegs 3801088 4505600 bochSegs_7 = true := by decide +kernel

end C100a
