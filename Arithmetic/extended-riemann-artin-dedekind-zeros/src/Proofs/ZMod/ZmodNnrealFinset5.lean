module

public import Proofs.Measure.MeasureZmodCoprime9
public import Proofs.Measure.MeasureZmodDist30
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs319

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def aux_sym_565 (σ₁ σ₀ : Type) [Fintype σ₁] [Fintype σ₀] : Finset (σ₁ ⊕ σ₀) :=
  Finset.univ.filter fun α => α.isRight

def auxDef_4718 (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) : σ₁ ⊕ σ₀ → ℕ := Sum.elim (fun i => q (Sum.inl i)) q'

instance h_step_47947 {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (α : σ₁ ⊕ σ₀) : NeZero (auxDef_4718 q q' α) := by
  cases α <;> simp only [auxDef_4718, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

variable (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ)

def zmodDef_140 (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) :
    ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') k)
  | (Sum.inl i, l) => ((p.1 (i, l)).val : ZMod _)
  | (Sum.inr i, l) => ((p.2 (i, l)).val : ZMod _)

variable [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

private theorem zmod_eq_lem_21 {m n : ℕ} [NeZero m] (h : m = n) (x : ZMod m) :
    (((x.val : ZMod n)).val : ZMod m) = x := by
  subst h
  simp

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem aux_eq_lem_8241 (i : σ₁) (l : Fin N) :
    auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [auxDef_9962, aux_sym_565]

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem aux_eq_lem_10709 (i : σ₀) (l : Fin N) :
    auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (Sum.inr i, l) = q' i := by
  simp [auxDef_9962, aux_sym_565, auxDef_4718]

private def zmodDef_155 (b : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') k)) :
    (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1)) :=
  (fun k => ((b (Sum.inl k.1, k.2)).val : ZMod _), fun k => ((b (Sum.inr k.1, k.2)).val : ZMod _))

private def zmodDef_32 :
    ((∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) ≃
      ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') k) where
  toFun := zmodDef_140 N q q'
  invFun := zmodDef_155 N q q'
  left_inv p := Prod.ext (funext fun k => zmod_eq_lem_21 (aux_eq_lem_8241 N q q' k.1 k.2).symm (p.1 k))
    (funext fun k => zmod_eq_lem_21 (aux_eq_lem_10709 N q q' k.1 k.2).symm (p.2 k))
  right_inv b := by
    funext k
    rcases k with ⟨i | i, l⟩
    · exact zmod_eq_lem_21 (aux_eq_lem_8241 N q q' i l) (b (Sum.inl i, l))
    · exact zmod_eq_lem_21 (aux_eq_lem_10709 N q q' i l) (b (Sum.inr i, l))

theorem aux_lem_4075 : AuxNs234 (zmodDef_140 N q q') :=
  aux_sym_4249.aux_sym_1256.aux_lem_18682 (zmodDef_32 N q q')

def auxDef_7435 {w : AuxNs1686} (aux_sym_9563 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (aux_sym_9563 α)]
    (y : AuxStruct302 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    AuxStruct302 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) :=
  push (aux_sym_254 (zmodDef_140 N q q') (aux_lem_4075 N q q')
    (zmodNnrealDef_36 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 y ρ))

variable {N}

def auxDef_4307 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ) : Δ → (σ₁ ⊕ σ₀) × Fin N → ℤ
  | d, (Sum.inl i, l) => t d (i, l)
  | _, (Sum.inr _, _) => 0

def zmodDef_147 {Q : σ₁ × Fin N → ℕ} {P : (σ₁ ⊕ σ₀) × Fin N → ℕ} (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) :
    ∀ k, ZMod (Q k) :=
  fun k => B k + ((X (Sum.inl k.1, k.2)).val : ZMod (Q k))

end aux_sym_10207.AuxNs200.AuxNs319
