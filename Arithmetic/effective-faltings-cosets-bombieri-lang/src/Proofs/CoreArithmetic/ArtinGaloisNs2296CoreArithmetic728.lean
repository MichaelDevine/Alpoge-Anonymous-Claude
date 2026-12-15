module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableLePred6
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

def coreArithmeticDef_728 (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def coreArithmeticDef_1334 (d H b : ℕ) : ℕ := coreArithmeticDef_728 d H + 18 * (d + 1) * (b + 1)

def coreArithmeticDef_1138 (H : ℕ) : ℕ := 2 * H + 3

def coreArithmeticDef_2942 (a : ℕ) : ℕ := 4 * (a + 1)

def coreArithmeticDef_336 (a b : ℕ) : ℕ := 12 * (coreArithmeticDef_2942 a + 1) * (b + 1)

noncomputable def prodDef_42 (f : ℤ[X]) (J l : ℕ) : ℤ[X] :=
  ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ))

def coreArithmeticDef_274 (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def coreArithmeticDef_1550 (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  coreArithmeticDef_274 d H J (coreArithmeticDef_1138 H) * 2 ^ (J * d) *
      K (J * d) (coreArithmeticDef_274 d H J (coreArithmeticDef_1138 H)) 0 +
    coreArithmeticDef_274 d H J (coreArithmeticDef_1138 H)

def coreArithmeticDef_1402 (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (coreArithmeticDef_2942 a * coreArithmeticDef_1138 H + d * coreArithmeticDef_336 a b) + coreArithmeticDef_1334 d H b

def coreArithmeticDef_652 (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  coreArithmeticDef_1402 d H a b ^ (a + 1) + coreArithmeticDef_336 a b * coreArithmeticDef_1138 H +
    9 * coreArithmeticDef_1550 K d H (coreArithmeticDef_336 a b) * coreArithmeticDef_1334 d H b ^ (4 * a + 5) + 1

def coreArithmeticDef_1662 (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  coreArithmeticDef_652 K d H a b + (3 * (b + 1) * 4 ^ (k * coreArithmeticDef_1334 d H b)) ^ (a + 1)

def coreArithmeticDef_1528 (d H : ℕ) : ℕ := coreArithmeticDef_728 d H + 2 * d + 2

noncomputable def coreArithmeticDef_278 (d H k : ℕ) : ℝ := 1 / (2 * 4 ^ (k * coreArithmeticDef_1528 d H))

def coreArithmeticDef_524 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  coreArithmeticDef_1662 K d H k 0 (4 * 4 ^ (k * coreArithmeticDef_1528 d H))

def coreArithmeticDef_2700 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  coreArithmeticDef_1662 K 1 1 2 a b

end Corollaries.ArtinGaloisNs2296
