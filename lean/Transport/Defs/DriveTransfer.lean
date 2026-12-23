/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.ModalMatrix

@[expose] public section
noncomputable section
open Real
namespace Transport.DriveTransfer

def slopes (t : ℝ) (a : Harmonics) : Harmonics :=
  a.map fun e => (e.1, t*e.2)

/-- Change the imposed drive by the factor t. Only the slope coefficients
and the flux multiplier change in the data of the certificate. -/
def profile (t : ℝ) (P : Profile) : Profile :=
  { P with a := slopes t P.a, b := slopes t P.b, lam := t*P.lam }

/-- The real part stays fixed and the imaginary part scales by t.
The last identity is the entrywise conjugate interpolation in (B5). -/
def Interpolates (t : ℝ) (z w : ℂ) : Prop :=
  w.re = z.re ∧ w.im = t*z.im ∧
  w = ((1+(t:ℂ))/2)*z + ((1-(t:ℂ))/2)*star z

open ModalMatrix

/-- The (i,j) matrix block in density and potential coordinates,
applied between a row vector (a,b) and a column vector (x,y).
Unit vectors select each of its four entries. -/
def cell (P : Profile) (c : Params) (k : ℝ) (i j : ℕ) (a b x y : ℂ) : ℂ :=
  star a * (NN P c k i j * x + NP P c k i j * y) +
  star b * (star (NP P c k j i) * x + PP P c k i j * y)

/-- The same matrix block in density and PV coordinates. -/
def pvCell (P : Profile) (c : Params) (k : ℝ) (i j : ℕ) (a b x y : ℂ) : ℂ :=
  cell P c k i j a (-(a+b)/(S k i:ℂ)) x (-(x+y)/(S k j:ℂ))

end Transport.DriveTransfer
end
