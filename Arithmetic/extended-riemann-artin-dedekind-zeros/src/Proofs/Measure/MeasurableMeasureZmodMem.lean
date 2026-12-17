module
public import Proofs.Measure.MeasureZmodPrime69
public import Proofs.Metric.ZmodPrimeDist25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

inductive AuxInd (G : Set W.M.F) : W.M.F → Prop
  | pt {x : W.M.F} : x ∈ G → AuxInd G x
  | box {x y : W.M.F} : AuxInd G x → AuxInd G y → AuxInd G (x ⊞₂ y)

def auxDef_826 {r : ℕ} (I : Set ℝ) (t : aux_decl_584 r) : Prop := ∀ i j μ, μ ∉ I → t i j μ = 0

def zmodDef_283 {r : ℕ} (S : aux_sym_10109 D) (n : ℕ) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (I : Set ℝ) : Set W.M.F :=
  {x | ∃ (t : aux_decl_584 r) (u : AuxNs269), auxDef_3059 n t ∧ auxDef_826 I t ∧ x = zmodDef_159 S n t Z u}

structure NnrealStruct2 (p n : ℕ) where
  a : ℝ≥0
  lo : ℝ
  aux_sym_7644 : ℕ
  b : ℕ → ℝ → ℝ≥0
  c : ℕ → ℝ → ℝ≥0
  a_pos : 0 < a
  fld_1020 : 2 ≤ lo
  fld_1534 : 3 * (a : ℝ) ≤ p * lo
  fld_2396 : aux_sym_7644 ≤ n
  fld_371 : aux_sym_9833.AuxNs5949 aux_sym_7644 b
  fld_1563 : aux_sym_9833.AuxNs5949 aux_sym_7644 c
  fld_1478 : ∀ j μ, b j μ ≤ 1
  fld_188 : ∀ j μ, b j μ ≠ 0 → lo < μ ∧ μ ∈ aux_decl_165 p
  fld_2915 : ∀ j μ, c j μ ≠ 0 → lo < μ ∧ μ ∈ aux_decl_165 p
  fld_2702 : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ

def auxDef_1974 (a : ℝ) : Set ℝ := {μ | 0.76 * a ≤ μ}

def aux_sym_8122 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ :=
  max 0 (6 * min (a * b j μ) μ - 3 * a * b j μ - 2 * μ)

def nnrealIndicatorDef_4 (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j =>
  (auxDef_1974 a).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2) + aux_sym_8122 a b j μ * aux_sym_7793 r i).toNNReal

def auxDef_12375 (a : ℝ) (B : Set ℝ) (e : ℕ) : Set ℝ := (B \ auxDef_1974 a) ∩ {μ | |a - e * μ| < μ / 3}

def aux_sym_8722 (a : ℝ) (e : ℕ) (μ : ℝ) : ℝ := max 0 (μ - 3 * |a - e * μ|)

def nnrealIndicatorDef_2 (r : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (aux_sym_7644 : ℕ) (B : Set ℝ) (e : ℕ) : aux_decl_584 r := fun i j =>
  (auxDef_12375 a B e).indicator fun μ =>
    if j < aux_sym_7644 then (3 * a * ((c j μ : ℝ) + r / 2) + aux_sym_8722 a e μ * aux_sym_7793 r i).toNNReal else 0

def finsetDef_406 (a lo : ℝ) : Finset ℕ := (Finset.range (⌊3 * a / lo⌋₊ + 1)).filter Odd

def iUnionDef_2 (a lo : ℝ) (B : Set ℝ) : Set ℝ := (auxDef_1974 a ∪ ⋃ e ∈ finsetDef_406 a lo, auxDef_12375 a B e)ᶜ

def nnrealIndicatorDef_8 (r : ℕ) (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : aux_decl_584 r := fun _ j =>
  (iUnionDef_2 a lo B).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2)).toNNReal

open Classical in
def measurableDef {n : ℕ} (L : NnrealStruct2 p n) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ j μ, μ ∉ auxDef_1974 L.a → L.b j μ = if j < L.aux_sym_7644 ∧ μ ∈ B then 1 else 0

def zmodFinsetDef_15 (S : aux_sym_10109 D) {n : ℕ} (L : NnrealStruct2 p n) (r : ℕ) (N : Finset (OnePoint (ZMod p)))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (y : OnePoint (ZMod p) → W.M.F) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n))
    (s : AuxNs269) : W.M.F :=
  aux_sym_312 p N (fun v => zmodDef_159 S n (L.a • nnrealDef_146 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.aux_sym_205 p)

def aux_decl_862 (p r n : ℕ) : ℝ := (r + 1) * r ^ 2 * n * Real.log p

end aux_sym_10207.AuxNs4689
