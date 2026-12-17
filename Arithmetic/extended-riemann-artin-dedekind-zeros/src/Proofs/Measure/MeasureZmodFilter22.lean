module
public import Proofs.Measure.MeasureFilterExp7
public import Proofs.Measure.MeasureZmodFilter4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686}

abbrev auxDef_993 (G : Type) (κ m : ℕ) : Type := (G × Fin κ) × Fin (m + 1)

def zmodFinsetDef_19 {G : Type} {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) {q : auxDef_993 G κ m → ℕ}
    (Z : ∀ α, ZMod (q α)) (γ : G → aux_sym_8954 𝓔 N) : ∀ α, ZMod (q α) :=
  aux_sym_86.zmodDef_66 Z fun α => finsetDef_400 𝓔 N (γ α.1.1) (α.1.2, α.2)

def nnrealFinsetIndicatorDef_8 (g : aux_sym_6503) {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565),
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) *
      (g.aux_sym_2084 i).indicator 1 μ

def sum_aux_3 (ρ : AuxNs269 → ℝ≥0) : ℝ≥0 := ∑ i : Fin 3, aux_sym_4323 (aux_sym_1160 i) * ρ (aux_sym_1160 i)


section AuxNs3089

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def zmodDef_234 (q q' : σ → ℕ) : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  toFun V := (fun α => V.1 α - ((V.2 α).val : ZMod (q α)), V.2)
  invFun V := (fun α => V.1 α + ((V.2 α).val : ZMod (q α)), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def zmodNnrealDef_37 (lam c : ℝ≥0) (y₁ : AuxStruct302 w (∀ α, ZMod (q α))) (y₂ : AuxStruct302 w (∀ α, ZMod (q' α))) :
    AuxStruct302 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  AuxNs207.nnreal_aux lam Prod.snd
    (AuxNs207.add (AuxNs207.aux_sym_254 (zmodDef_234 q q') (AuxNs207.aux_lem_18682 _) (AuxNs207.aux_sym_254 Prod.fst AuxNs207.aux_lem_22755 y₁))
      (AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 (AuxStruct302.smul c y₂)))

end AuxNs3089

section Degrees

variable {κ m k : ℕ}

def auxDef_4143 (k : ℕ) (D : AuxStruct196 κ k → ℤ) : AuxStruct196 κ m → ℤ :=
  fun α => if h : (α.2 : ℕ) ≤ k then D (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) else 0

def zmodFinsetDef_29 (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) (h_step_31778 : Finset (AuxStruct196 κ k → ℤ)) (aux_sym_10933 : ℕ) (x : aux_sym_8954 𝓔 N)
    (γ : aux_sym_8954 h_step_31778 aux_sym_10933) : aux_sym_8954 𝓔 N :=
  (x.1, fun α => x.2 α + (auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α : ZMod N))

def auxDef_4222 (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) {N₁ : ℕ} (x : aux_sym_8954 𝓔 N) (D : AuxStruct196 κ k → ZMod N₁) : aux_sym_8954 𝓔 N :=
  (x.1, fun α => x.2 α + (auxDef_4143 k (fun β => ((D β).val : ℤ)) α : ZMod N))

def nnrealDef_215 (m k : ℕ) : AuxNs269 → ℝ≥0
  | none => 0
  | some _ => ((m - k : ℕ) : ℝ≥0)

end Degrees

end aux_sym_10207.AuxNs77
