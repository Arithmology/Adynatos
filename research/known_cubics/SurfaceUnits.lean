import CharacterLaws
import PureRule
namespace Check.Surface
open Adynatos.Pure
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

theorem twoRules : Rules 2 3 two := by
  refine ⟨twoProd,fun a _ => by simp [two,readTwo,emb]; decide,unitFromPositive twoProd ?_⟩
  intro x hx
  by_contra nz
  exact excludeOrbit (step:=1) (d:=2) (m:=1) (u:=⟨5,4,3⟩)
    (P:=fun y => N 2 y = 1 ∧ two y ≠ 0)
    (r:=12) (s:=2) (k:=9) (l:=3) (a:=2) (b:=2) (c:=2)
    (by decide) (by decide) (by decide) (stableCharacter twoProd (by decide) (by decide))
    (stableCharacter twoProd (by decide) (by decide)) (fun _ _ => one_dvd _) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) x hx ⟨hx,nz⟩

theorem sixRules : Rules 6 3 six := by
  refine ⟨sixProd,fun a _ => by simp [six,emb],unitFromPositive sixProd ?_⟩
  intro x hx
  by_contra nz
  exact excludeOrbit (step:=1) (d:=6) (m:=1) (u:=⟨109,60,33⟩)
    (P:=fun y => N 6 y = 1 ∧ six y ≠ 0)
    (r:=18) (s:=2) (k:=52) (l:=7) (a:=7) (b:=4) (c:=2)
    (by decide) (by decide) (by decide) (stableCharacter sixProd (by decide) (by decide))
    (stableCharacter sixProd (by decide) (by decide)) (fun _ _ => one_dvd _) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) x hx ⟨hx,nz⟩
end Check.Surface
