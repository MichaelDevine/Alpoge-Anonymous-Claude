module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation56

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
  {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs2798 ρ} {Z : AuxNs455 k r}

namespace AuxNs455

private theorem sum_eq_lem_664 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.aux_sym_198 ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (sum_eq_of_derivation_lem_31 δ hδ X)

private theorem sum_eq_lem_292 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.aux_sym_198 ω a X = ∑ p, Z.aux_sym_198 ω (I₀ p) X * Z.aux_sym_198 ω a (δ p) := by
  have h := congrArg (Z.derivationLinearMapRingHomDef_2 ω a) (sum_eq_of_derivation_lem_31 δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, eq_of_derivation_lem_705] using h

theorem eq_zero_of_derivation_aeval_lem {deg : h_step_17734 → ℕ} (h_step_9996 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.aux_sym_223) (h_step_3592 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (h_step_26873 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.aux_sym_198 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_step_12634 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.aux_sym_198 ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.aux_sym_198 ω a (δ q)) = 0)
    (h_step_9001 : ∀ i j, Z.aux_sym_198 ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.aux_sym_198 ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.aux_sym_198 ω (I₀ p) (V j) * δ p (Z.aux_sym_198 ω a (δ q)) = 0 := fun j a q => by
    rw [← sum_eq_lem_664 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.aux_sym_198 ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.aux_sym_198 ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.aux_sym_198 ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.aux_sym_198 ω (P i) (δ p), fun _ _ => rfl⟩
  have h_step_5348 : ∀ j p, Z.aux_sym_198 ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (h_step_26873 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have h_step_27416 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h_step_9001 i j, sum_eq_lem_292 δ hδ (P i) (V j)]
    simp only [hH, h_step_5348, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_44576 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [sum_eq_lem_664 δ hδ]
    exact h_step_12634 _ (hu c) s p
  have h_step_37990 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_step_44576, hV]
  have h_step_23180 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => eq_zero_of_derivation_matrix_lem (V c) (mul_eq_one_comm.mp h_step_27416) (h_step_37990 c) s j
  have h_step_35034 : ∀ i j a, V i (Z.aux_sym_198 ω a (V j)) = 0 := fun i j a => by
    rw [sum_eq_lem_292 δ hδ a (V j)]
    simp [h_step_5348, Finset.sum_mul, Derivation.leibniz, h_step_23180, h_step_44576, hV]
  refine ⟨fun i j => ?_, h_step_35034⟩
  rw [sum_eq_of_derivation_lem_31 δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← (aux_lem_22285 k r h_step_17734 ρ deg h_step_9996 ω Z h_step_3592).2.2 hω (I₀ p) (V i) (V j), h_step_35034, h_step_35034,
    sub_zero, zero_smul]

end AuxNs455

end AuxNs3019.AuxNs4389
