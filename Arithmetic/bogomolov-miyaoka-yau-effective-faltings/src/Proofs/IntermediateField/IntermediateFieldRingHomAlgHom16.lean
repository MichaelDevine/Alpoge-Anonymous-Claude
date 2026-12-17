import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomDefs

noncomputable section

namespace aux_sym_5167.AuxNs6291

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def aux_sym_10631 : Subfield F where
  carrier := {f | ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f}
  mul_mem' ha hb j σ h := by rw [map_mul, ha j σ h, hb j σ h]
  add_mem' ha hb j σ h := by rw [map_add, ha j σ h, hb j σ h]
  one_mem' j _ _ := map_one j
  zero_mem' j _ _ := map_zero j
  neg_mem' ha j σ h := by rw [map_neg, ha j σ h]
  inv_mem' a ha j σ h := by rw [map_inv₀, ha j σ h]

def AuxNs1018 (g n : ℕ) (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  ∃ (i : aux_sym_3255 Ω F →ₐ[ℂ] K) (p : Fin n → aux_sym_10631 Ω F →+* K),
    (∀ l (μ : aux_sym_3255 Ω F) (f : aux_sym_10631 Ω F), f.1 = algebraMap Ω F μ.1 → p l f = i μ) ∧
    IntermediateField.adjoin ℂ (Set.range i ∪ ⋃ l, Set.range (p l)) = ⊤ ∧ Algebra.trdeg ℂ K = (3 * g - 3 + n : ℕ)

def auxDef_4237 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ μ ∈ aux_sym_3255 Ω F, σ μ = μ) ↔
    ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) ∧
  (∀ j : F ≃ₐ[Ω] F, j = 1) ∧ (∀ c, algebraMap Ω F c ∈ aux_sym_10631 Ω F ↔ c ∈ aux_sym_3255 Ω F) ∧
  IntermediateField.adjoin Ω (aux_sym_10631 Ω F : Set F) = ⊤ ∧
  ∀ n, ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), AuxNs1018 Ω F g n K

end aux_sym_5167.AuxNs6291
