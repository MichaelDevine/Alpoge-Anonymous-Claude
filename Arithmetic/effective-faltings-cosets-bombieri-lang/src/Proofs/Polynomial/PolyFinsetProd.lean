module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom41
public import Proofs.NumberField.NumberFieldPolyCoeff2

@[expose] public section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

def auxDef_3375 (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def auxDef_6334 (d H b : ℕ) : ℕ := auxDef_3375 d H + 18 * (d + 1) * (b + 1)

def auxDef_5464 (H : ℕ) : ℕ := 2 * H + 3

def auxDef_14256 (a : ℕ) : ℕ := 4 * (a + 1)

def auxDef_1467 (a b : ℕ) : ℕ := 12 * (auxDef_14256 a + 1) * (b + 1)

noncomputable def polyProdDef_5 (f : ℤ[X]) (J l : ℕ) : ℤ[X] :=
  ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ))

def auxDef_1113 (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def auxDef_7391 (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  auxDef_1113 d H J (auxDef_5464 H) * 2 ^ (J * d) *
      K (J * d) (auxDef_1113 d H J (auxDef_5464 H)) 0 +
    auxDef_1113 d H J (auxDef_5464 H)

def auxDef_6739 (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (auxDef_14256 a * auxDef_5464 H + d * auxDef_1467 a b) + auxDef_6334 d H b

def auxDef_2961 (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  auxDef_6739 d H a b ^ (a + 1) + auxDef_1467 a b * auxDef_5464 H +
    9 * auxDef_7391 K d H (auxDef_1467 a b) * auxDef_6334 d H b ^ (4 * a + 5) + 1

def auxDef_7861 (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  auxDef_2961 K d H a b + (3 * (b + 1) * 4 ^ (k * auxDef_6334 d H b)) ^ (a + 1)

def auxDef_7246 (d H : ℕ) : ℕ := auxDef_3375 d H + 2 * d + 2

noncomputable def auxDef_1141 (d H k : ℕ) : ℝ := 1 / (2 * 4 ^ (k * auxDef_7246 d H))

def auxDef_2377 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  auxDef_7861 K d H k 0 (4 * 4 ^ (k * auxDef_7246 d H))

def auxDef_13088 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  auxDef_7861 K 1 1 2 a b

end AuxNs3019.AuxNs5030
