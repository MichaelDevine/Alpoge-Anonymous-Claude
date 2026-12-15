import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct552
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois554

namespace CoreArithmeticNs2522

open Finset CombinatoricsGraphNs334

def coreArithmeticDef_538 (g N : ℕ) : ℕ := abelianHeightsDef_44 (coreArithmeticDef_1312 (core_arithmetic_eq_lem_14880 g N) 8 (4 * (g + 1)) (4 ^ g))

def coreArithmeticDef_1506 (t : ℕ) : ℕ := wittSubspaceDef_174 t (2 * (t * t)) ^ 2

def coreArithmeticDef_2448 (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def sumDef_604 (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * coreArithmeticDef_1530 g
  let d := coreArithmeticDef_2762 g k N
  artinGaloisDef_1532 e N d (artinGaloisDef_554 g k N d)).factorial

def sumDef_68 (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * coreArithmeticDef_1530 g
  let d := coreArithmeticDef_2762 g k N
  let n := artinGaloisDef_554 g k N d
  (2 * 3 ^ artinGaloisDef_1114 g d n (coreArithmeticDef_538 g N) (∑ m ∈ range (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1)), C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def sum_exists_lem_172 (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (coreArithmeticDef_1506 (G + x.1 + sumDef_604 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (sumDef_68 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionBound (g d : ℕ) : ℕ :=
  let G := 8 * g * coreArithmeticDef_2448 (g + d)
  ((sum_exists_lem_172 e C G)^[G + 1] (1, 1)).2

def IsCoreArithmeticEqPred1888 : Prop :=
  ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ g d, SchemesCurvesNs338 g d (torsionBound e C g d)

end CoreArithmeticNs2522
