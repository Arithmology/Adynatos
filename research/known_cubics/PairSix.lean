import PairLaw
import SurfaceTransfer

namespace Adynatos.Pure

def readWild (x y : T (ZMod 9)) : ZMod 3 :=
  let f := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  f (x.a*(x.b-x.c)-x.b^2) + Check.Surface.readTwo (y.a-y.b+y.c) (y.b-2*y.c) y.c

theorem wildLaw : PairLaw.Cancels 6 2 3 9 readWild := by
  intro x y nz cop simple same
  simpa only [readWild,red,map_pow,map_mul,map_sub,map_intCast,Check.Surface.six,Check.Surface.two]
    using Check.Surface.cancellation nz cop simple same

end Adynatos.Pure
