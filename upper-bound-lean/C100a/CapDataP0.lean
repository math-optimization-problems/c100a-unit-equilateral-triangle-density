module

public import C100a.CapDataP0_0
public import C100a.CapDataP0_1
public import C100a.CapDataP0_2
public import C100a.CapDataP0_3
public import C100a.CapDataP0_4
public import C100a.CapDataP0_5
public import C100a.CapDataP0_6
public import C100a.CapDataP0_7
public import C100a.CapDataP0_8
public import C100a.CapDataP0_9
public import C100a.CapDataP0_10
public import C100a.CapDataP0_11
public import C100a.CapDataP0_12
public import C100a.CapDataP0_13
public import C100a.CapDataP0_14
public import C100a.CapDataP0_15

@[expose] public section

namespace C100a

def capP0 (mc : Nat) : Nat × Nat :=
  let lo := mc &&& 1023
  match mc >>> 10 with
  | 0 => capP0_0 lo
  | 1 => capP0_1 lo
  | 2 => capP0_2 lo
  | 3 => capP0_3 lo
  | 4 => capP0_4 lo
  | 5 => capP0_5 lo
  | 6 => capP0_6 lo
  | 7 => capP0_7 lo
  | 8 => capP0_8 lo
  | 9 => capP0_9 lo
  | 10 => capP0_10 lo
  | 11 => capP0_11 lo
  | 12 => capP0_12 lo
  | 13 => capP0_13 lo
  | 14 => capP0_14 lo
  | 15 => capP0_15 lo
  | _ => (0, 0)

end C100a
