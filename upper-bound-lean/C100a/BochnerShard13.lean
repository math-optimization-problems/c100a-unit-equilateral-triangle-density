module

public import C100a.BesselSegCheck

@[expose] public section

namespace C100a

def bochSegs_13 : List (Int × Int) := [
  (7405568, 7471104), (7471104, 7536640), (7536640, 7602176), (7602176, 7667712),
  (7667712, 7733248), (7733248, 7798784), (7798784, 7864320), (7864320, 7995392),
  (7995392, 8126464), (8126464, 8257536), (8257536, 8388608), (8388608, 8454144),
  (8454144, 8486912)
]

theorem bochShardOk_13 : checkBochnerSegs 7405568 8486912 bochSegs_13 = true := by decide +kernel

end C100a
