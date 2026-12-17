module
public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

open Classical

section AuxNs4519

def aux_sym_637 (β : ℝ) (r : ℕ) : ℕ := ⌈60 * (r : ℝ) / β⌉₊

def aux_sym_3513 (β : ℝ) (r : ℕ) : ℕ := aux_sym_637 β r + 2 * r

def auxDef_7852 (β : ℝ) (r : ℕ) : ℝ := (2 - β / 2) * aux_sym_637 β r / (3 * aux_sym_3513 β r)

def aux_sym_9400 (h : ℝ) : ℝ := 7 / 5 * h

def aux_sym_8062 (h η : ℝ) (k : ℤ) : ℝ := h * Real.exp ((k + 1) * η)

def expDef_20 (h η β : ℝ) (k : ℤ) : Prop :=
  aux_sym_9400 h * (1 - β) ≤ h * Real.exp (k * η) ∧ aux_sym_8062 h η k ≤ aux_sym_9400 h * (1 + β)

def logDef_79 (η : ℝ) : ℤ := ⌈Real.log 2 / η⌉

def auxDef_7234 (η : ℝ) (k₀ k : ℤ) : Prop := k₀ ≤ k ∧ k < logDef_79 η

def expDef_70 (h η : ℝ) (k₀ : ℤ) : Set ℝ :=
  {μ | h * Real.exp (k₀ * η) < μ ∧ μ ≤ h * Real.exp (logDef_79 η * η)}

end AuxNs4519

section AuxNs5457

variable (h η β : ℝ) (r : ℕ)

def auxDef_8924 (b c : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (3 * aux_sym_9400 h * (c + aux_sym_637 β r * b / 2) +
      max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) * ((aux_sym_637 β r : ℝ) / 2 - l)) /
    (3 * aux_sym_9400 h * aux_sym_3513 β r)

def auxDef_14038 (b c : aux_sym_2427) (l : ℕ) : aux_sym_2427 := fun j k =>
  Real.toNNReal (auxDef_8924 h β r (b j k) (c j k) l (aux_sym_8062 h η k))

def aux_sym_9073 (ω : aux_sym_2427) (l : ℕ) : aux_sym_2427 := auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l

variable (k₀ : ℤ)

def aux_sym_9583 (ω : aux_sym_2427) : aux_sym_2427 := fun j k =>
  if expDef_20 h η β k then ω j k else if auxDef_7234 η k₀ k then (if j < r then 1 else 0) else 0

def aux_sym_6792 (ω : aux_sym_2427) : aux_sym_2427 := fun j k =>
  if expDef_20 h η β k then (r : ℝ≥0) * ω j k
  else if auxDef_7234 η k₀ k then (if j < r then ((2 * r - j : ℕ) : ℝ≥0) else 0) else 0

def AuxNs1422 (ω : aux_sym_2427) (l : ℕ) : aux_sym_2427 := fun j k =>
  (((aux_sym_637 β r - l : ℕ) : ℝ≥0) * aux_sym_9583 h η β r k₀ ω j k + aux_sym_6792 h η β r k₀ ω j k) / (aux_sym_3513 β r : ℝ≥0)

def aux_sym_8204 (ω : aux_sym_2427) (l : ℕ) : aux_sym_2427 := fun j k =>
  if expDef_20 h η β k then auxDef_14038 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k
  else if auxDef_7234 η k₀ k then
    (if j < r then Real.toNNReal ((2 - 4 / 5 * β) * aux_sym_637 β r / (3 * aux_sym_3513 β r)) else 0)
  else 0

def aux_sym_8100 (l : ℕ) : aux_sym_2427 := fun ν k =>
  if expDef_20 h η β k then
    Real.toNNReal (auxDef_8924 h β r (max 0 (1 - (ν : ℝ) / r)) (r * max 0 (1 - (ν : ℝ) / r)) l (aux_sym_8062 h η k) -
      auxDef_7852 β r)
  else 0

end AuxNs5457

section AuxNs5963

variable (Φ : Type) (β : ℝ) (r : ℕ)

abbrev aux_sym_4585 : Type := (Φ × Fin (r + 1)) × Fin (aux_sym_637 β r + 1)

variable {Φ β r} (h η : ℝ) (k₀ : ℤ)

def auxDef_6766 (h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427) : aux_sym_4585 Φ β r → aux_sym_2427 := fun x =>
  aux_sym_9073 h η β r (h_step_51540 x.1) x.2

def auxDef_1082 : aux_sym_4585 Φ β r → aux_sym_2427 := fun x => aux_sym_8204 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) x.2

def auxDef_11121 : aux_sym_4585 Φ β r → aux_sym_2427 := fun x => AuxNs1422 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ x.1.2) x.2

def auxDef_13411 : aux_sym_4585 Φ β r → aux_sym_2427 := fun x j k => aux_sym_8100 h η β r x.2 (x.1.2 + j) k

end AuxNs5963

section Map

variable {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

def nnrealDef_89 (β : ℝ) (r : ℕ) (l : Fin (aux_sym_637 β r + 1)) : ℝ≥0 :=
  ((aux_sym_637 β r - l + r : ℕ) : ℝ≥0) / (aux_sym_3513 β r : ℝ≥0)

def auxDef_5671 (q : ℕ) :
    aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => q) ≃ (Fin (aux_sym_637 β r + 1) → aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q) where
  toFun X l α := X (α, l)
  invFun Y x := Y x.2 x.1
  left_inv X := rfl
  right_inv Y := rfl

def aux_decl_291 {q : ℕ} [NeZero q] (y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)) :
    AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q) :=
  AuxNs207.aux_sym_254 (auxDef_5671 q) (AuxNs207.aux_lem_18682 _) (AuxStruct302.aux_decl_151 fun l => AuxStruct302.smul (nnrealDef_89 β r l) y)

def aux_sym_9018 {q : ℕ} [NeZero q] (v : AuxNs269) (q' : ℕ) [NeZero q'] (Y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q)) :
    AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q') :=
  AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
    (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => q') v (2 * r : ℝ≥0) (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) Y))

def auxDef_8627 : Fin 3 → ℤ := ![1, 2, -1]

theorem aux_injective_lem_52 : Function.Injective auxDef_8627 := by
  unfold Function.Injective auxDef_8627
  decide

def auxDef_9483 (h : ℝ) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q'] (R₀ : ℕ)
    (Y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q)) : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q') :=
  AuxNs207.aux_sym_5632 aux_injective_lem_52 (0, 1) (Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r)) R₀ fun i =>
    aux_sym_9018 (some (auxDef_8627 i)) q' Y

end Map

section Hyp

structure aux_sym_25 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) : Prop where
  h_pos : 0 < h
  fld_2271 : 0 < β
  fld_1526 : β ≤ 1 / 20
  fld_2681 : 0 < η
  fld_1681 : η ≤ β / 100
  fld_2639 : 1 ≤ r
  fld_2185 : k₀ ≤ 0

end Hyp

end aux_sym_10207.AuxNs200
