import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs10

open Encodable
variable {α : Type*} [Primcodable α]

def polynomialRingsDef_846 (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end ExplicitBounds.LinearRecurrenceNatNs.LinearRecurrenceNatNs10

namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev CoreArithmeticStruct10 (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end ExplicitBounds.TorusFourierNs22

namespace CombinatoricsGraphNs334

open Complex Module

variable {σ : Type} [Fintype σ]

def abelianHeightsDef_650 (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def abelianHeightsDef_52 (B : ℕ) : ℕ := (abelianHeightsDef_650 B + 1) ^ (B + 1)

def abelianHeightsDef_400 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * abelianHeightsDef_650 B + 2) ^ (2 * B * abelianHeightsDef_650 B) *
    (abelianHeightsDef_52 B + 1)) ^ 3 ^ abelianHeightsDef_52 B

def abelianHeightsDef_44 (B : ℕ) : ℕ := abelianHeightsDef_52 B + abelianHeightsDef_400 B * B

end CombinatoricsGraphNs334

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

def coreArithmeticDef_640 (g : ℕ) : ℕ := 4 * 4 ^ g

def coreArithmeticDef_1726 (g : ℕ) : ℕ := (g + 3) * coreArithmeticDef_640 g + 1

variable {g : ℕ}

def coreArithmeticDef_998 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def coreArithmeticDef_2902 (g : ℕ) : ℕ := coreArithmeticDef_1726 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def coreArithmeticDef_1096 (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ coreArithmeticDef_1726 g

def coreArithmeticDef_714 (g M R : ℕ) : ℕ :=
  coreArithmeticDef_998 g M + coreArithmeticDef_2902 g + 2 ^ coreArithmeticDef_1726 g * coreArithmeticDef_1096 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end CoreArithmeticNs2522

end

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {g : ℕ}

def coreArithmeticDef_1530 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end CoreArithmeticNs2522

end

namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def coreArithmeticDef_2590 (b : CoreArithmeticStruct10 n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end ExplicitBounds.TorusFourierNs22

namespace WittSubspaceNs1178

open Module Function Set

def matrix_linear_eq_lem_192 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (matrix_linear_eq_lem_192 e)^[n + 1] n

end WittSubspaceNs1178

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def IsCombinatoricsGraphNeZeroPred8 (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end CoreArithmeticNs2522

end

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex CombinatoricsGraphNs334

def core_arithmetic_eq_lem_14880 (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * IsCombinatoricsGraphNeZeroPred8 g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * IsCombinatoricsGraphNeZeroPred8 g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end CoreArithmeticNs2522

end

namespace CombinatoricsGraphNs334

def coreArithmeticDef_1312 (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end CombinatoricsGraphNs334

section
open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Module

def wittSubspaceDef_174 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def computableDef_38 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ wittSubspaceDef_174 g N *
    ((g + 2) ^ wittSubspaceDef_174 g N + wittSubspaceDef_174 g N)) +
    wittSubspaceDef_174 g N

end CoreArithmeticNs2522

end

section
open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open WittSubspaceNs1178 Module Function Set

def core_arithmetic_eq_lem_288 (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def card_eq_lem_300 (k g N : ℕ) : ℕ := (core_arithmetic_eq_lem_288 k g N + 1) * k + 2

def coreArithmeticDef_2414 (k g N : ℕ) : ℕ :=
  core_arithmetic_eq_lem_288 k g N + card_eq_lem_300 k g N * N ^ (2 * g) + card_eq_lem_300 k g N + k + 1

def degree_2 (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (coreArithmeticDef_2414 k g N) + card_eq_lem_300 k g N * N ^ (2 * g) * k + k

end CoreArithmeticNs2522

end

section
open ExplicitBounds.LinearRecurrenceNatNs
namespace ExplicitBounds.ArtinGaloisNs2628

open Module Real Finset

def towerConst (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end ExplicitBounds.ArtinGaloisNs2628

end

section
open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open CombinatoricsGraphNs334

def coreArithmeticDef_1824 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  coreArithmeticDef_1530 g * (degree_2 e (computableDef_38 g (coreArithmeticDef_1530 g)) g (coreArithmeticDef_1530 g)).factorial

def coreArithmeticDef_1710 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  WittSubspaceNs1178.bound e (coreArithmeticDef_2414 (computableDef_38 g (coreArithmeticDef_1530 g)) g (coreArithmeticDef_1530 g))

def sumDef_642 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  coreArithmeticDef_1710 e g * (abelianHeightsDef_44 (coreArithmeticDef_714 g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (coreArithmeticDef_1710 e g), C n d

def coreArithmeticDef_2866 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := sumDef_642 e C g (coreArithmeticDef_1824 e g) d

end CoreArithmeticNs2522

end

section
open ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.ArtinGaloisNs2628

open Matrix Module

def IsFinrankNeZeroPred (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end ExplicitBounds.ArtinGaloisNs2628

end

section
open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open CombinatoricsGraphNs334

def coreArithmeticDef_2372 (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end CoreArithmeticNs2522

end
