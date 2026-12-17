module

public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureZmodLog5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.Filter aux_sym_10207.aux_sym_86

open Classical

def nnrealDef_104 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : aux_sym_2427 := fun j k =>
  if j < g k then ((5 * r + (r - (l + j)) - (l + j + 1 - g k) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) else 0

def logNnrealDef_4 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : aux_sym_2427 := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r : ℝ≥0)
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

variable (w : aux_sym_9833.AuxNs1686)

def expDef_21 {σ₀ : Type} (η : ℝ) (m : ℕ) (g : σ₀ → ℤ → ℕ) : Prop :=
  (∀ α k, g α k ≤ m) ∧ ∀ α k, g α k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

structure AuxStruct309 (sc : AuxStruct286) (h η : ℝ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (g : σ₀ → ℤ → ℕ)
    (q : ℕ) [NeZero q] (D R o ε lo U δ : ℝ) where
  st : AuxStruct23 w sc h η (fun α => aux_sym_2427.aux_decl_583 (g α)) (fun _ : σ₀ => q) D R o ε
  abv : aux_sym_7357.AuxNs6750 sc (fun α => (aux_sym_2427.aux_decl_583 (g α)).aux_sym_3831 h η) st.y lo U δ

variable {w}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def zmodDef_82 (σ : Type) (r q : ℕ) :
    (∀ _ : σ × Fin (r + 1), ZMod q) ≃ (∀ _ : Fin (r + 1), ∀ _ : σ, ZMod q) where
  toFun X l a := X (a, l)
  invFun Y α := Y α.2 α.1
  left_inv _ := rfl
  right_inv _ := rfl

def nnrealDef_57 (r : ℕ) {q : ℕ} [NeZero q] (y : AuxStruct302 w (Box fun _ : σ => q)) :
    AuxStruct302 w (Box fun _ : σ × Fin (r + 1) => q) :=
  aux_sym_254 (zmodDef_82 σ r q) (AuxNs207.aux_lem_18682 _)
    (AuxStruct302.aux_decl_151 fun l : Fin (r + 1) => AuxStruct302.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) y)

def nnrealDef_174 (r : ℕ) {q : ℕ} [NeZero q] (y : AuxStruct302 w (Box fun _ : σ => q)) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0)
    (R : ℕ) : AuxStruct302 w (Box fun _ : σ × Fin (r + 1) => q') :=
  AuxStruct302.smul (10 * r : ℝ≥0)⁻¹ (nnrealDef_221 ϖ R fun v => aux_sym_201 (fun _ : σ × Fin (r + 1) => q') v 0 (nnrealDef_57 r y))

def nnrealDef_143 (a : aux_sym_2427) (θ : ℝ≥0) : aux_sym_2427 := fun j k => a j k - θ

def nnrealDef_27 (a : aux_sym_2427) (θ : ℝ≥0) : aux_sym_2427 := fun j k => min (a j k) θ

def nnrealDef_111 (c : ℝ≥0) (a : aux_sym_2427) : aux_sym_2427 := fun j k => c * a j k

variable (w)

structure SqrtNnrealCardStruct (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (a b : σ → aux_sym_2427) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ) where
  y : AuxStruct302 w (Box fun _ : σ => q)
  rat : AuxNs243 y R D o
  aux_sym_9458 : aux_sym_1607 y ≤ ν
  aux_sym_3679 : ∃ ζ : ∀ α, ZmodDistLogStruct2 w sc q ((a α).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
    aux_sym_7087 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (e * Real.sqrt (Fintype.card σ))
  abv : aux_sym_7357.AuxNs6750 sc (fun α => (a α).aux_sym_3831 h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α, ZmodDistLogStruct2 w sc q₁ ((b α).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α)) →
    Le zmodDef_292 y (AuxNs207.add (AuxStruct302.aux_sym_8746 θ) (AuxStruct302.smul c (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302)))
      (δ₁ * Real.sqrt (Fintype.card σ))
  mod : AuxNs462 y aux_sym_10453 h_step_45206 em

structure LogStruct (c : ℕ) (Θ : ℝ) (sc : AuxStruct286) (h η : ℝ) (M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ sc.T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  aux_sym_4386 : sc.n * Real.log sc.Y ≤ Θ
  hT : Real.log (h * sc.T) ≤ Θ
  aux_sym_10092 : 0 < η
  aux_sym_6187 : η ≤ 1 / 10000
  fld_2754 : 2 ≤ sc.n

def auxDef_7392 {σ : Type} {q q₂ q₃ : ℕ} (p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) (d : Box fun _ : σ => q₃) :
    (Box fun _ : σ => q) × (Box fun _ : σ => q₂) :=
  (p.1, zmodDef_292 p.2 d)

structure ZmodSqrtNnrealStruct (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₂ q₃ : ℕ) [NeZero q]
    [NeZero q₂] [NeZero q₃] (a b : σ → aux_sym_2427) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ) where
  y : AuxStruct302 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))
  rat : AuxNs243 y R D o
  aux_sym_9458 : aux_sym_1607 y ≤ ν
  aux_sym_3679 : ∃ (h_step_49150 : ∀ α, ZmodDistLogStruct2 w sc q ((nnrealDef_27 (a α) θ).aux_sym_3831 h η))
      (h_step_44586 : ∀ α, ZmodDistLogStruct2 w sc q₂ ((nnrealDef_143 (a α) θ).aux_sym_3831 h η)),
    (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_49150 α)) ∧ (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_44586 α)) ∧
    aux_sym_7087 y (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302))
      (e * Real.sqrt (Fintype.card σ))
  abv : aux_sym_7357.AuxNs6750 sc (Sum.elim (fun α => (nnrealDef_27 (a α) θ).aux_sym_3831 h η) fun α => (nnrealDef_143 (a α) θ).aux_sym_3831 h η)
    (aux_sym_254 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
      (aux_sym_1256.aux_lem_18682 _) y) lo U δ
  upper : ∀ ζ : ∀ α, ZmodDistLogStruct2 w sc q₃ ((b α).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
    Le auxDef_7392 y (AuxStruct302.smul c (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (δ₁ * Real.sqrt (Fintype.card σ))
  mod : AuxNs462 y aux_sym_10453 h_step_45206 em

end aux_sym_10207.AuxNs259
