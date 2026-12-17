import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Proofs.Matrix.MatrixComplexComputable2

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open NumberField Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

def listDef_27 (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (AuxNs5323.auxDef_9396 b).map (· :: l))^[k] [[]]

end AuxNs4304

end

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

def auxDef_1989 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def auxDef_13393 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def auxDef_14108 (e : ℕ → ℕ) (n r : ℕ) : ℕ := AuxNs6749.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def auxDef_10069 (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end AuxNs4304

end

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Module

def auxDef_4689 (g k N d : ℕ) : ℕ :=
  2 * d * (N ^ (2 * g)) ^ d + auxDef_1742 g (2 * k * (d * N ^ 2)) + g

def auxDef_13363 (e : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  (auxDef_14108 e n (auxDef_10069 n * d + 1) + n * n) * (d * N ^ 2)

def auxDef_9564 (g d n c s : ℕ) : ℕ :=
  d * ((auxDef_10069 n * d + 1) * (c + (g + 1) * (3 * d * auxDef_1989 d)) +
  auxDef_10069 n * ((4 ^ g + 1) * d + d * auxDef_1989 d + 1) + s) +
    ((4 ^ g + 1) * d + d * auxDef_1989 d)

end AuxNs4304

end

namespace AuxNs4304

open Finset AuxNs2315

def aux_sym_1997 (g N : ℕ) : ℕ := auxDef_629 (auxDef_6241 (aux_decl_772 g N) 8 (4 * (g + 1)) (4 ^ g))

def aux_sym_5676 (t : ℕ) : ℕ := auxDef_1742 t (2 * (t * t)) ^ 2

def auxDef_11901 (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def sumDef_223 (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * aux_sym_5756 g
  let d := auxDef_13393 g k N
  auxDef_13363 e N d (auxDef_4689 g k N d)).factorial

def sumDef_22 (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * aux_sym_5756 g
  let d := auxDef_13393 g k N
  let n := auxDef_4689 g k N d
  (2 * 3 ^ auxDef_9564 g d n (aux_sym_1997 g N) (∑ m ∈ range (auxDef_14108 e n (auxDef_10069 n * d + 1)),
    C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def aux_decl_733 (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (aux_sym_5676 (G + x.1 + sumDef_223 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (sumDef_22 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def auxDef_661 (g d : ℕ) : ℕ :=
  let G := 8 * g * auxDef_11901 (g + d)
  ((aux_decl_733 e C G)^[G + 1] (1, 1)).2

end AuxNs4304

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def auxDef_8533 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * auxDef_10764 g 2).factorial

end AuxNs4304

end

section
open aux_sym_4781.AuxNs25
namespace AuxNs4304

open AuxNs2315

def aux_decl_718 (e : ℕ → ℕ) (g : ℕ) : ℕ := auxDef_8698 e g * auxDef_8533 g

end AuxNs4304

end

section
open aux_sym_4781 aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open Matrix Module NumberField

def auxDef_5965 (n : ℕ) : ℕ :=
  (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

end AuxNs4304

end

section
open aux_sym_4781
namespace AuxNs4304

open NumberField IntermediateField Finset

def sumDef_214 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := AuxNs5712.auxDef_743 (auxDef_5965 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1),
    C g d)

def auxDef_1357 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  sumDef_214 (aux_decl_718 e) fun g => finsetSumDef_161 e C g (aux_decl_718 e g)

end AuxNs4304

end

section
open aux_sym_4781 aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open NumberField Module Real

def auxDef_6245 (n : ℕ) : ℕ :=
  AuxNs5712.auxDef_743 n + AuxNs5712.auxDef_5311 (AuxNs5712.auxDef_743 n)

end AuxNs4304

end

namespace AuxNs5799

open RealInnerProductSpace Module Matrix

def auxDef_14166 (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def aux_sym_2436 (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def auxDef_7805 (t : ℕ) : ℕ := 2 * aux_sym_2436 t * (aux_sym_2436 t).factorial

def auxDef_5010 (t : ℕ) : ℕ :=
  t.factorial * (auxDef_7805 t * (t * (auxDef_14166 t * (auxDef_7805 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end AuxNs5799

namespace AuxNs5799

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {t c : ℕ}

def auxDef_5711 (t : ℕ) : ℕ := t.factorial *
  (auxDef_7805 t * (t * (auxDef_14166 t * t * (auxDef_7805 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end AuxNs5799

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

def listSumDef_2 (g M H : ℕ) : ℕ :=
  ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

end AuxNs4304

end

namespace AuxNs4304

open Matrix AuxNs5799 Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

def auxDef_7730 (t : ℕ) : ℕ :=
  t * t * (auxDef_14166 (t * t) * t.factorial * auxDef_7805 (t * t)) ^ 2 + t

end AuxNs4304

section
open aux_sym_4781 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open NumberField Module
open scoped IntermediateField

def auxDef_10994 (n : ℕ) : ℕ := (2 ^ n).factorial * n

def auxDef_2691 (n : ℕ) : ℕ := auxDef_10994 n + (n.factorial ^ ((auxDef_10994 n ^ auxDef_10994 n + 1) *
  (2 * (auxDef_10994 n ^ auxDef_10994 n) ^ 2)) * 2 ^ auxDef_10994 n + 2) ^ auxDef_10994 n

end AuxNs4304

end

section
open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

def aux_decl_888 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

end AuxNs4304

end

section
open aux_sym_4781
namespace AuxNs4304

open Module

def auxDef_9565 (b k : ℕ) : ℕ := 16 * k * auxDef_1742 b (16 * k) * k

def auxDef_6211 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ auxDef_1742 b (16 * k)) ^ 2 *
    (aux_decl_888 B (auxDef_1742 b (16 * k) * aux_decl_888 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + auxDef_1742 b (16 * k) + aux_decl_888 B B * n + n

end AuxNs4304

end

namespace AuxNs4254

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def auxDef_6014 (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end AuxNs4254

section
open aux_sym_4781 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

section
open Matrix Module NumberField

def auxDef_12525 (b n : ℕ) : ℕ :=
  auxDef_5965 b + n + 3 ^ (AuxNs5712.auxDef_5311 (auxDef_5965 b) * (n * n.factorial + n + 1))

end

end AuxNs4304

end

section
open aux_sym_4781
namespace AuxNs4304.AuxNs237

open NumberField AuxNs5799 AuxNs4254

def sumDef_48 (H : ℕ) : ℕ :=
  ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def auxDef_5756 (b n E : ℕ) : ℕ :=
  let Y := AuxNs5712.auxDef_5311 E * (auxDef_12525 b n * (auxDef_12525 b n).factorial + auxDef_12525 b n +
    1)
  auxDef_6014 ((sumDef_48 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def auxDef_3089 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (auxDef_5010 (t * t)).factorial * (auxDef_5010 (t * t)).factorial

def auxDef_2851 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * auxDef_7805 (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

def auxDef_2535 (t : ℕ) : ℕ := (auxDef_5711 (auxDef_2851 t)).factorial * t.factorial * t.factorial

def auxDef_3869 (t : ℕ) : ℕ := auxDef_2535 (t + (16 ^ t) ^ t * 16)

def auxDef_9525 (b S : ℕ) : ℕ := auxDef_3869 (auxDef_3089 (S + 16 * b) + 2 * b)

def aux_decl_505 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def auxDef_8602 (t : ℕ) : ℕ := aux_decl_505 (auxDef_7730 t) + t * t

def aux_sym_8016 (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def auxDef_9112 (n : ℕ) : ℕ := 3 ^ (aux_sym_8016 (n + 8) + n)

def auxDef_3945 (b S k : ℕ) : ℕ :=
  auxDef_9112 (auxDef_6245 (b + 8 + k.factorial) + S +
    (9 * b + (auxDef_8602 (S + 16 * b + k)).factorial))

def auxDef_5032 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (AuxNs5712.auxDef_5311 D * (n * n.factorial + n + 1)) + (AuxNs5712.auxDef_743
    (b + t) +
    3 ^ (AuxNs5712.auxDef_5311 (AuxNs5712.auxDef_743 (b + t)) * (n * n.factorial + n + 1))) +
      (auxDef_3945 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + aux_sym_8016 B

def auxDef_13821 (b n S : ℕ) : ℕ :=
  let k := (auxDef_9525 b S).factorial
  let B := auxDef_5032 b n S (auxDef_9565 b k)
  let D := auxDef_6211 b n k B + n * B * (2 * auxDef_9565 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def sumDef_70 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := auxDef_6245 (b + 8 * auxDef_8533 g + k.factorial) + auxDef_3945 b S k +
    (g + g + 1 + 8 * auxDef_8533 g)
  listSumDef_2 g (8 * auxDef_8533 g) (3 ^ (aux_sym_8016 Y + Y)) * 2 ^ k.factorial ^ (g + g)

def auxDef_8678 (n : ℕ) : ℕ := sumDef_48 (auxDef_2691 n) * n ^ sumDef_48 (auxDef_2691 n)

def auxDef_137 (b n S : ℕ) : ℕ :=
  sumDef_70 b S (auxDef_9525 b S) * auxDef_8678 (3 ^ (2 * b * (2 * b)) + n + 3)

end AuxNs4304.AuxNs237

end

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

def listSumDef_12 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  auxDef_6245 n + auxDef_6245 n * ((List.range (auxDef_6245 n + 1)).map
    (auxDef_13883 e C g)).sum

def auxDef_8483 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  listSumDef_12 e C (8 * x.1) (x.1 + auxDef_8698 e (8 * x.1) + x.2.1) +
    listSumDef_12 e C x.1 (x.1 + auxDef_8698 e x.1 + x.2.1 + x.2.2)

end AuxNs4304

end

namespace AuxNs2441

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def auxDef_4996 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def auxDef_3798 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end AuxNs2441

section
open aux_sym_4781.AuxNs25
namespace AuxNs2441

open Matrix

def auxDef_8962 (t : ℕ) : ℕ := t * t * (t + auxDef_4996 t)

def aux_decl_545 (t : ℕ) : ℕ :=
  auxDef_3798 t ((1 + t ^ 2 + (2 + auxDef_3798 t (2 * t * (t + auxDef_4996 t)))) *
    auxDef_8962 t)

def aux_sym_2420 (t : ℕ) : ℕ := (t * aux_decl_545 t + 1) ^ (2 * aux_decl_545 t + 1) ^ (t * (t * t))

def auxDef_1635 (t : ℕ) : ℕ :=
  auxDef_3798 t (auxDef_8962 t + t * t * (aux_sym_2420 t * aux_sym_2420 t * auxDef_8962 t))

end AuxNs2441

end

namespace AuxNs5799

open RealInnerProductSpace Module

def auxDef_10390 (t : ℕ) : ℕ := AuxNs2441.auxDef_1635 (t + (t * auxDef_7805 t) ^ 2)

end AuxNs5799

section
open aux_sym_4781.AuxNs25
namespace AuxNs4304

open Matrix AuxNs5799 RealInnerProductSpace

def aux_sym_9852 (t : ℕ) : ℕ :=
  t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * auxDef_7805 (t * t))

def auxDef_905 (t : ℕ) : ℕ := auxDef_10390 (aux_sym_9852 t) * t

end AuxNs4304

end

namespace AuxNs4304

open Matrix

def auxDef_3189 (t : ℕ) : ℕ := auxDef_905 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

end AuxNs4304

section
open aux_sym_4781.AuxNs25
namespace AuxNs4304

open Matrix


def auxDef_14082 (t : ℕ) : ℕ :=
  auxDef_3189 t + t.factorial * (t.factorial * auxDef_3189 t + 1) ^ t

end AuxNs4304

end

namespace AuxNs4304

variable {β D S : ℕ → ℕ}

namespace AuxNs237

def auxDef_11887 (b S k : ℕ) : ℕ := auxDef_14082 (auxDef_3089 (S + 16 * b) + k + 2 * b)

end AuxNs237

end AuxNs4304
