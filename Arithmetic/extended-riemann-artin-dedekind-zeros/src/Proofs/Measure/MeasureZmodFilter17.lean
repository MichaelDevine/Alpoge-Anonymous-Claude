module
public import Proofs.Measure.MeasureZmodFilter22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686}

def nnrealFinsetIndicatorDef_4 (g : aux_sym_6503) (i₀ kl aux_sym_2565 k row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565),
    if (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k) then (g.aux_sym_2084 i).indicator 1 μ else 0

theorem aux_sym_5515 (g : aux_sym_6503) {κ k : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ k) :
    nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α = nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k α.2 := rfl

def nnrealDef_127 (m k : ℕ) : ℝ≥0 := ((m - k : ℕ) : ℝ≥0) / (5 * m)

def aux_decl_526 (g : aux_sym_6503) (i₀ kl aux_sym_2565 m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) : ℕ → ℕ → ℝ → ℝ≥0 := fun row j μ =>
  if row ≤ k ∧ t row j μ = 1 then nnrealDef_127 m k + (1 - nnrealDef_127 m k) * nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ else t row j μ

def nnrealDef_218 (g : aux_sym_6503) (i₀ kl aux_sym_2565 m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ≥0
  | 0 => nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m
  | d + 1 => aux_decl_526 g i₀ kl aux_sym_2565 m (m - (d + 1)) (nnrealDef_218 g i₀ kl aux_sym_2565 m d)

def aux_decl_930 (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if t row j μ = 1 then 1 else 0

def nnrealDef_132 (m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if t row j μ = 1 then nnrealDef_127 m k else t row j μ

def zmodDef_214 {κ m k : ℕ} (Q q' : ℕ) :
    ((AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ k → ZMod q')) ≃ ((AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ k → ZMod q')) where
  toFun V := (fun α => V.1 α - ((auxDef_4143 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  invFun V := (fun α => V.1 α + ((auxDef_4143 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def zmodDef_272 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : AuxStruct302 w (AuxStruct196 κ m → ZMod Q)) (y₂ : AuxStruct302 w (AuxStruct196 κ k → ZMod q')) :
    AuxStruct302 w ((AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ k → ZMod q')) :=
  AuxNs207.add (AuxNs207.aux_sym_254 Prod.fst AuxNs207.aux_lem_22755 y₁) (AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 y₂)

def zmodDef_78 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : AuxStruct302 w (AuxStruct196 κ m → ZMod Q))
    (y₂ : AuxStruct302 w (AuxStruct196 κ k → ZMod q')) : AuxStruct302 w (AuxStruct196 κ m → ZMod Q) :=
  AuxNs207.push (AuxNs207.aux_sym_254 (zmodDef_214 (κ := κ) (m := m) (k := k) Q q') (AuxNs207.aux_lem_18682 _) (zmodDef_272 y₁ y₂))

end aux_sym_10207.AuxNs77.AuxNs909
