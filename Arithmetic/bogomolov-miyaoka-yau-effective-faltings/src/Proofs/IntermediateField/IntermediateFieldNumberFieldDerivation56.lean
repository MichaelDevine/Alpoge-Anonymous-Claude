module
public import Proofs.NumberField.NumberFieldDerivationMvpoly29
public import Proofs.NumberField.NumberFieldMvpolyMatrix86
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrix6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
  {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (Z : AuxNs455 k r)

namespace AuxNs455

def derivationLinearMapRingHomDef_2 (a : Fin ω.g) : Derivation ℚ Z.K Z.K →ₗ[Z.K] Z.K where
  toFun := Z.aux_sym_198 ω a
  map_add' δ δ' := by
    simp only [aux_sym_198, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [aux_sym_198, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem eq_of_derivation_lem_705 (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) :
    Z.derivationLinearMapRingHomDef_2 ω a δ = Z.aux_sym_198 ω a δ := rfl

variable {ω Z}

theorem sum_eq_of_derivation_lem_31 {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K) :
    X = ∑ p, Z.aux_sym_198 ω (I₀ p) X • δ p := by
  have h_step_24246 : ∀ p, Z.aux_sym_198 ω (I₀ p) X = δ.repr X p := by
    intro p
    conv_lhs => rw [← δ.sum_repr X]
    rw [← eq_of_derivation_lem_705, map_sum]
    simp only [map_smul, eq_of_derivation_lem_705, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h_step_24246]
  exact (δ.sum_repr X).symm

theorem eq_zero_of_derivation_aeval_lem_2 {deg : h_step_17734 → ℕ} (h_step_9996 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.aux_sym_223) (h_step_3592 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  have hsymm := (aux_lem_22285 k r h_step_17734 ρ deg h_step_9996 ω Z h_step_3592).2.2 hω
  rw [sum_eq_of_derivation_lem_31 δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hsymm]
  simp only [hδ]
  split_ifs <;> simp

theorem eq_of_derivation_aeval_lem_2 {deg : h_step_17734 → ℕ} (h_step_9996 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.aux_sym_223) (h_step_3592 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.aux_sym_198 ω a (δ q)) = δ q (Z.aux_sym_198 ω a (δ p)) := by
  have h := (aux_lem_22285 k r h_step_17734 ρ deg h_step_9996 ω Z h_step_3592).2.2 hω a (δ p) (δ q)
  have h0 : Z.aux_sym_198 ω a 0 = 0 := by simp [aux_sym_198]
  rw [eq_zero_of_derivation_aeval_lem_2 h_step_9996 hω h_step_3592 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

theorem iff_of_derivation_matrix_lem {I₀ : Fin Z.n → Fin ω.g} (δ : Fin Z.n → Derivation ℚ Z.K Z.K)
    (aux_sym_8683 : ∀ I, Z.aux_sym_177 ω I₀ I = (Matrix.of fun i p => Z.aux_sym_198 ω (I i) (δ p)).det)
    (aux_sym_1515 : ∀ a p, Z.aux_sym_198 ω a (δ p) = Z.aux_sym_177 ω I₀ (Function.update I₀ p a))
    (X : Derivation ℚ Z.K Z.K) :
    (∀ I, X (Z.aux_sym_177 ω I₀ I) = 0) ↔ ∀ a p, X (Z.aux_sym_198 ω a (δ p)) = 0 := by
  constructor
  · intro h a p
    rw [aux_sym_1515]
    exact h _
  · intro h I
    rw [aux_sym_8683]
    exact det_eq_zero_of_derivation_matrix_lem X _ fun i j => by simpa using h (I i) j

theorem intermediate_field_iff_of_derivation_lem (I₀ : Fin Z.n → Fin ω.g) (X : Derivation ℚ Z.K Z.K) :
    (∀ y ∈ IntermediateField.adjoin ℚ (Set.range (Z.aux_sym_177 ω I₀)), X y = 0) ↔
      ∀ I, X (Z.aux_sym_177 ω I₀ I) = 0 := by
  constructor
  · intro h I
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨I, rfl⟩)
  · intro h y hy
    exact eq_zero_of_derivation_lem_67 X (by rintro _ ⟨I, rfl⟩; exact h I) hy

end AuxNs455

end AuxNs3019.AuxNs4389
