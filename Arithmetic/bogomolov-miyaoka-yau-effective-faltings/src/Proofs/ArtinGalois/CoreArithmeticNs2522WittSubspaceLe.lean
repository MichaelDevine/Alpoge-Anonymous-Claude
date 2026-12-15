import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Proofs.CoreArithmetic.LinearRecurrenceNatNs10PolynomialRings846

section
open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open NumberField Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

def IsWittSubspaceLePred60 (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (LinearRecurrenceNatNs10.polynomialRingsDef_846 b).map (· :: l))^[k] [[]]

end CoreArithmeticNs2522

end

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

def coreArithmeticDef_418 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def coreArithmeticDef_2762 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def coreArithmeticDef_2918 (e : ℕ → ℕ) (n r : ℕ) : ℕ := WittSubspaceNs1178.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def coreArithmeticDef_2118 (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end CoreArithmeticNs2522

end

section
open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Module

def artinGaloisDef_554 (g k N d : ℕ) : ℕ :=
  2 * d * (N ^ (2 * g)) ^ d + wittSubspaceDef_174 g (2 * k * (d * N ^ 2)) + g

def artinGaloisDef_1532 (e : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1) + n * n) * (d * N ^ 2)

def artinGaloisDef_1114 (g d n c s : ℕ) : ℕ :=
  d * ((coreArithmeticDef_2118 n * d + 1) * (c + (g + 1) * (3 * d * coreArithmeticDef_418 d)) +
  coreArithmeticDef_2118 n * ((4 ^ g + 1) * d + d * coreArithmeticDef_418 d + 1) + s) +
    ((4 ^ g + 1) * d + d * coreArithmeticDef_418 d)

end CoreArithmeticNs2522

end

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
  (2 * 3 ^ artinGaloisDef_1114 g d n (coreArithmeticDef_538 g N) (∑ m ∈ range (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1)),
    C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def sum_exists_lem_172 (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (coreArithmeticDef_1506 (G + x.1 + sumDef_604 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (sumDef_68 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionBound (g d : ℕ) : ℕ :=
  let G := 8 * g * coreArithmeticDef_2448 (g + d)
  ((sum_exists_lem_172 e C G)^[G + 1] (1, 1)).2

end CoreArithmeticNs2522

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def polynomialRingsDef_776 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * computableDef_38 g 2).factorial

end CoreArithmeticNs2522

end

section
open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open CombinatoricsGraphNs334

def core_arithmetic_eq_lem_12580 (e : ℕ → ℕ) (g : ℕ) : ℕ := coreArithmeticDef_1824 e g * polynomialRingsDef_776 g

end CoreArithmeticNs2522

end

section
open ExplicitBounds ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open Matrix Module NumberField

def coreArithmeticDef_1242 (n : ℕ) : ℕ :=
  (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

end CoreArithmeticNs2522

end

section
open ExplicitBounds
namespace CoreArithmeticNs2522

open NumberField IntermediateField Finset

def artinGaloisDef_1416 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := ArtinGaloisNs2628.IsFinrankNeZeroPred (coreArithmeticDef_1242 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1),
    C g d)

def artinGaloisDef_182 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  artinGaloisDef_1416 (core_arithmetic_eq_lem_12580 e) fun g => sumDef_642 e C g (core_arithmetic_eq_lem_12580 e g)

end CoreArithmeticNs2522

end

section
open ExplicitBounds ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open NumberField Module Real

def computableDef_24 (n : ℕ) : ℕ :=
  ArtinGaloisNs2628.IsFinrankNeZeroPred n + ArtinGaloisNs2628.towerConst (ArtinGaloisNs2628.IsFinrankNeZeroPred n)

end CoreArithmeticNs2522

end

namespace MatrixLinearNs2430

open RealInnerProductSpace Module Matrix

def matrixLinearDef_1620 (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def lin_indep_eq_lem_20 (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def matrixLinearDef_866 (t : ℕ) : ℕ := 2 * lin_indep_eq_lem_20 t * (lin_indep_eq_lem_20 t).factorial

def IsMatrixLinearLePred68 (t : ℕ) : ℕ :=
  t.factorial * (matrixLinearDef_866 t * (t * (matrixLinearDef_1620 t * (matrixLinearDef_866 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end MatrixLinearNs2430

namespace MatrixLinearNs2430

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {t c : ℕ}

def IsMatrixLinearLePred74 (t : ℕ) : ℕ := t.factorial *
  (matrixLinearDef_866 t * (t * (matrixLinearDef_1620 t * t * (matrixLinearDef_866 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end MatrixLinearNs2430

section
open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

def IsFinrankExistsPred2 (g M H : ℕ) : ℕ :=
  ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open Matrix MatrixLinearNs2430 Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

def computableDef_26 (t : ℕ) : ℕ :=
  t * t * (matrixLinearDef_1620 (t * t) * t.factorial * matrixLinearDef_866 (t * t)) ^ 2 + t

end CoreArithmeticNs2522

section
open ExplicitBounds ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open NumberField Module
open scoped IntermediateField

def artinGaloisDef_1252 (n : ℕ) : ℕ := (2 ^ n).factorial * n

def IsFinrankCardExistsPred4 (n : ℕ) : ℕ := artinGaloisDef_1252 n + (n.factorial ^ ((artinGaloisDef_1252 n ^ artinGaloisDef_1252 n + 1) *
  (2 * (artinGaloisDef_1252 n ^ artinGaloisDef_1252 n) ^ 2)) * 2 ^ artinGaloisDef_1252 n + 2) ^ artinGaloisDef_1252 n

end CoreArithmeticNs2522

end

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

def abelianHeightsDef_662 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

end CoreArithmeticNs2522

end

section
open ExplicitBounds
namespace CoreArithmeticNs2522

open Module

def abelianHeightsDef_582 (b k : ℕ) : ℕ := 16 * k * wittSubspaceDef_174 b (16 * k) * k

def IsAbelianHeightsNeZeroPred42 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ wittSubspaceDef_174 b (16 * k)) ^ 2 *
    (abelianHeightsDef_662 B (wittSubspaceDef_174 b (16 * k) * abelianHeightsDef_662 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + wittSubspaceDef_174 b (16 * k) + abelianHeightsDef_662 B B * n + n

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2488

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def coreArithmeticDef_1256 (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end CoreArithmeticNs2488

section
open ExplicitBounds ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

section
open Matrix Module NumberField

def IsDiscrFinrankMatrixExistsPred8 (b n : ℕ) : ℕ :=
  coreArithmeticDef_1242 b + n + 3 ^ (ArtinGaloisNs2628.towerConst (coreArithmeticDef_1242 b) * (n * n.factorial + n + 1))

end

end CoreArithmeticNs2522

end

section
open ExplicitBounds
namespace CoreArithmeticNs2522.CoreArithmeticNs120

open NumberField MatrixLinearNs2430 CoreArithmeticNs2488

def abelianHeightsDef_184 (H : ℕ) : ℕ :=
  ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def abelianHeightsDef_378 (b n E : ℕ) : ℕ :=
  let Y := ArtinGaloisNs2628.towerConst E * (IsDiscrFinrankMatrixExistsPred8 b n * (IsDiscrFinrankMatrixExistsPred8 b n).factorial + IsDiscrFinrankMatrixExistsPred8 b n +
    1)
  coreArithmeticDef_1256 ((abelianHeightsDef_184 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def abelianHeightsDef_206 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (IsMatrixLinearLePred68 (t * t)).factorial * (IsMatrixLinearLePred68 (t * t)).factorial

def abelianHeightsDef_196 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * matrixLinearDef_866 (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

def abelianHeightsDef_176 (t : ℕ) : ℕ := (IsMatrixLinearLePred74 (abelianHeightsDef_196 t)).factorial * t.factorial * t.factorial

def abelianHeightsDef_264 (t : ℕ) : ℕ := abelianHeightsDef_176 (t + (16 ^ t) ^ t * 16)

def abelianHeightsDef_578 (b S : ℕ) : ℕ := abelianHeightsDef_264 (abelianHeightsDef_206 (S + 16 * b) + 2 * b)

def abelianHeightsDef_100 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def abelianHeightsDef_538 (t : ℕ) : ℕ := abelianHeightsDef_100 (computableDef_26 t) + t * t

def abelianHeightsDef_622 (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def artinGaloisDef_1064 (n : ℕ) : ℕ := 3 ^ (abelianHeightsDef_622 (n + 8) + n)

def abelianHeightsDef_268 (b S k : ℕ) : ℕ :=
  artinGaloisDef_1064 (computableDef_24 (b + 8 + k.factorial) + S +
    (9 * b + (abelianHeightsDef_538 (S + 16 * b + k)).factorial))

def abelianHeightsDef_336 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (ArtinGaloisNs2628.towerConst D * (n * n.factorial + n + 1)) + (ArtinGaloisNs2628.IsFinrankNeZeroPred
    (b + t) +
    3 ^ (ArtinGaloisNs2628.towerConst (ArtinGaloisNs2628.IsFinrankNeZeroPred (b + t)) * (n * n.factorial + n + 1))) +
      (abelianHeightsDef_268 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + abelianHeightsDef_622 B

def abelianHeightsDef_838 (b n S : ℕ) : ℕ :=
  let k := (abelianHeightsDef_578 b S).factorial
  let B := abelianHeightsDef_336 b n S (abelianHeightsDef_582 b k)
  let D := IsAbelianHeightsNeZeroPred42 b n k B + n * B * (2 * abelianHeightsDef_582 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def sumDef_202 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := computableDef_24 (b + 8 * polynomialRingsDef_776 g + k.factorial) + abelianHeightsDef_268 b S k +
    (g + g + 1 + 8 * polynomialRingsDef_776 g)
  IsFinrankExistsPred2 g (8 * polynomialRingsDef_776 g) (3 ^ (abelianHeightsDef_622 Y + Y)) * 2 ^ k.factorial ^ (g + g)

def abelianHeightsDef_542 (n : ℕ) : ℕ := abelianHeightsDef_184 (IsFinrankCardExistsPred4 n) * n ^ abelianHeightsDef_184 (IsFinrankCardExistsPred4 n)

def abelianHeightsDef_6 (b n S : ℕ) : ℕ :=
  sumDef_202 b S (abelianHeightsDef_578 b S) * abelianHeightsDef_542 (3 ^ (2 * b * (2 * b)) + n + 3)

end CoreArithmeticNs2522.CoreArithmeticNs120

end

section
open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

def coreArithmeticDef_2552 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  computableDef_24 n + computableDef_24 n * ((List.range (computableDef_24 n + 1)).map
    (coreArithmeticDef_2866 e C g)).sum

def coreArithmeticDef_1784 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  coreArithmeticDef_2552 e C (8 * x.1) (x.1 + coreArithmeticDef_1824 e (8 * x.1) + x.2.1) +
    coreArithmeticDef_2552 e C x.1 (x.1 + coreArithmeticDef_1824 e x.1 + x.2.1 + x.2.2)

end CoreArithmeticNs2522

end

namespace MatrixLinearNs962

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def matrixLinearDef_566 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def matrixLinearDef_430 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end MatrixLinearNs962

section
open ExplicitBounds.LinearRecurrenceNatNs
namespace MatrixLinearNs962

open Matrix

def matrixLinearDef_1012 (t : ℕ) : ℕ := t * t * (t + matrixLinearDef_566 t)

def matrixLinearDef_276 (t : ℕ) : ℕ :=
  matrixLinearDef_430 t ((1 + t ^ 2 + (2 + matrixLinearDef_430 t (2 * t * (t + matrixLinearDef_566 t)))) *
    matrixLinearDef_1012 t)

def matrixLinearDef_348 (t : ℕ) : ℕ := (t * matrixLinearDef_276 t + 1) ^ (2 * matrixLinearDef_276 t + 1) ^ (t * (t * t))

def computableDef_6 (t : ℕ) : ℕ :=
  matrixLinearDef_430 t (matrixLinearDef_1012 t + t * t * (matrixLinearDef_348 t * matrixLinearDef_348 t * matrixLinearDef_1012 t))

end MatrixLinearNs962

end

namespace MatrixLinearNs2430

open RealInnerProductSpace Module

def computableDef_34 (t : ℕ) : ℕ := MatrixLinearNs962.computableDef_6 (t + (t * matrixLinearDef_866 t) ^ 2)

end MatrixLinearNs2430

section
open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open Matrix MatrixLinearNs2430 RealInnerProductSpace

def computableDef_40 (t : ℕ) : ℕ :=
  t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * matrixLinearDef_866 (t * t))

def computableDef_2 (t : ℕ) : ℕ := computableDef_34 (computableDef_40 t) * t

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open Matrix

def computableDef_14 (t : ℕ) : ℕ := computableDef_2 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

end CoreArithmeticNs2522

section
open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open Matrix


def computableDef_50 (t : ℕ) : ℕ :=
  computableDef_14 t + t.factorial * (t.factorial * computableDef_14 t + 1) ^ t

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

variable {β D S : ℕ → ℕ}

namespace CoreArithmeticNs120

def IsCoreArithmeticEqPred2532 (b S k : ℕ) : ℕ := computableDef_50 (abelianHeightsDef_206 (S + 16 * b) + k + 2 * b)

end CoreArithmeticNs120

end CoreArithmeticNs2522
