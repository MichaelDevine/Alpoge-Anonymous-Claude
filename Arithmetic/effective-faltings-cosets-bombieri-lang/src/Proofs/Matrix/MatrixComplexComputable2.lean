import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace aux_sym_4781.AuxNs25.AuxNs5323

open Encodable
variable {α : Type*} [Primcodable α]

def auxDef_9396 (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end aux_sym_4781.AuxNs25.AuxNs5323

namespace aux_sym_4781.AuxNs5210

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev auxDef_246 (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end aux_sym_4781.AuxNs5210

namespace AuxNs2315

open Complex Module

variable {σ : Type} [Fintype σ]

def aux_decl_865 (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def auxDef_787 (B : ℕ) : ℕ := (aux_decl_865 B + 1) ^ (B + 1)

def aux_decl_676 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * aux_decl_865 B + 2) ^ (2 * B * aux_decl_865 B) *
    (auxDef_787 B + 1)) ^ 3 ^ auxDef_787 B

def auxDef_629 (B : ℕ) : ℕ := auxDef_787 B + aux_decl_676 B * B

end AuxNs2315

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

def aux_sym_2368 (g : ℕ) : ℕ := 4 * 4 ^ g

def auxDef_8194 (g : ℕ) : ℕ := (g + 3) * aux_sym_2368 g + 1

variable {g : ℕ}

def aux_decl_630 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def auxDef_14034 (g : ℕ) : ℕ := auxDef_8194 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def aux_sym_4085 (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ auxDef_8194 g

def auxDef_3319 (g M R : ℕ) : ℕ :=
  aux_decl_630 g M + auxDef_14034 g + 2 ^ auxDef_8194 g * aux_sym_4085 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end AuxNs4304

end

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {g : ℕ}

def aux_sym_5756 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end AuxNs4304

end

namespace aux_sym_4781.AuxNs5210

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def auxDef_12637 (b : auxDef_246 n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end aux_sym_4781.AuxNs5210

namespace AuxNs6749

open Module Function Set

def aux_sym_302 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (aux_sym_302 e)^[n + 1] n

end AuxNs6749

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def auxDef_10090 (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end AuxNs4304

end

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex AuxNs2315

def aux_decl_772 (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * auxDef_10090 g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * auxDef_10090 g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end AuxNs4304

end

namespace AuxNs2315

def auxDef_6241 (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end AuxNs2315

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Module

def auxDef_1742 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def auxDef_10764 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ auxDef_1742 g N *
    ((g + 2) ^ auxDef_1742 g N + auxDef_1742 g N)) +
    auxDef_1742 g N

end AuxNs4304

end

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open AuxNs6749 Module Function Set

def aux_decl_430 (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def aux_sym_5050 (k g N : ℕ) : ℕ := (aux_decl_430 k g N + 1) * k + 2

def auxDef_11720 (k g N : ℕ) : ℕ :=
  aux_decl_430 k g N + aux_sym_5050 k g N * N ^ (2 * g) + aux_sym_5050 k g N + k + 1

def aux_sym_327 (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (auxDef_11720 k g N) + aux_sym_5050 k g N * N ^ (2 * g) * k + k

end AuxNs4304

end

section
open aux_sym_4781.AuxNs25
namespace aux_sym_4781.AuxNs5712

open Module Real Finset

def auxDef_5311 (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end aux_sym_4781.AuxNs5712

end

section
open aux_sym_4781.AuxNs25
namespace AuxNs4304

open AuxNs2315

def auxDef_8698 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  aux_sym_5756 g * (aux_sym_327 e (auxDef_10764 g (aux_sym_5756 g)) g (aux_sym_5756 g)).factorial

def auxDef_8119 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  AuxNs6749.bound e (auxDef_11720 (auxDef_10764 g (aux_sym_5756 g)) g (aux_sym_5756 g))

def finsetSumDef_161 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  auxDef_8119 e g * (auxDef_629 (auxDef_3319 g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (auxDef_8119 e g), C n d

def auxDef_13883 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := finsetSumDef_161 e C g (auxDef_8698 e g) d

end AuxNs4304

end

section
open aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs5712

open Matrix Module

def auxDef_743 (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end aux_sym_4781.AuxNs5712

end

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open AuxNs2315

def auxDef_11517 (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end AuxNs4304

end
