module
public import Proofs.MatrixLinear.GeneratedCotangentPolynomialRingsEq
public import Proofs.PolynomialRings.GeneratedCotangentSeriesArtinGaloisEq
public import Proofs.MatrixLinear.GeneratedCotangentMatrixLinear494

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
  {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (Z : PolynomialRingsNs116 k r)

namespace PolynomialRingsNs116

def artinGaloisDef_240 (a : Fin ω.g) : Derivation ℚ Z.K Z.K →ₗ[Z.K] Z.K where
  toFun := Z.sum_eq_lem_32 ω a
  map_add' δ δ' := by
    simp only [sum_eq_lem_32, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [sum_eq_lem_32, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem artin_galois_eq_lem_9282 (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) :
    Z.artinGaloisDef_240 ω a δ = Z.sum_eq_lem_32 ω a δ := rfl

variable {ω Z}

theorem sum_eq_lem_2372 {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K) :
    X = ∑ p, Z.sum_eq_lem_32 ω (I₀ p) X • δ p := by
  have h_step_hyp_27416 : ∀ p, Z.sum_eq_lem_32 ω (I₀ p) X = δ.repr X p := by
    intro p
    conv_lhs => rw [← δ.sum_repr X]
    rw [← artin_galois_eq_lem_9282, map_sum]
    simp only [map_smul, artin_galois_eq_lem_9282, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h_step_hyp_27416]
  exact (δ.sum_repr X).symm

theorem artin_galois_eq_zero_lem_208 {deg : h_step_hyp_20042 → ℕ} (h_step_hyp_11380 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed2) (h_step_hyp_4080 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  have hsymm := (matrix_linear_mem_lem_1874 k r h_step_hyp_20042 ρ deg h_step_hyp_11380 ω Z h_step_hyp_4080).2.2 hω
  rw [sum_eq_lem_2372 δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hsymm]
  simp only [hδ]
  split_ifs <;> simp

theorem artin_galois_eq_lem_2980 {deg : h_step_hyp_20042 → ℕ} (h_step_hyp_11380 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed2) (h_step_hyp_4080 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.sum_eq_lem_32 ω a (δ q)) = δ q (Z.sum_eq_lem_32 ω a (δ p)) := by
  have h := (matrix_linear_mem_lem_1874 k r h_step_hyp_20042 ρ deg h_step_hyp_11380 ω Z h_step_hyp_4080).2.2 hω a (δ p) (δ q)
  have h0 : Z.sum_eq_lem_32 ω a 0 = 0 := by simp [sum_eq_lem_32]
  rw [artin_galois_eq_zero_lem_208 h_step_hyp_11380 hω h_step_hyp_4080 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

theorem artin_galois_iff_of_matrix_det_lem {I₀ : Fin Z.n → Fin ω.g} (δ : Fin Z.n → Derivation ℚ Z.K Z.K)
    (log_height_finrank_le_lem_62 : ∀ I, Z.artin_galois_eq_lem_56 ω I₀ I = (Matrix.of fun i p => Z.sum_eq_lem_32 ω (I i) (δ p)).det)
    (zmodDef_48 : ∀ a p, Z.sum_eq_lem_32 ω a (δ p) = Z.artin_galois_eq_lem_56 ω I₀ (Function.update I₀ p a))
    (X : Derivation ℚ Z.K Z.K) :
    (∀ I, X (Z.artin_galois_eq_lem_56 ω I₀ I) = 0) ↔ ∀ a p, X (Z.sum_eq_lem_32 ω a (δ p)) = 0 := by
  constructor
  · intro h a p
    rw [zmodDef_48]
    exact h _
  · intro h I
    rw [log_height_finrank_le_lem_62]
    exact det_eq_zero_of_matrix_lem_10 X _ fun i j => by simpa using h (I i) j

theorem artin_galois_iff_lem_322 (I₀ : Fin Z.n → Fin ω.g) (X : Derivation ℚ Z.K Z.K) :
    (∀ y ∈ IntermediateField.adjoin ℚ (Set.range (Z.artin_galois_eq_lem_56 ω I₀)), X y = 0) ↔
      ∀ I, X (Z.artin_galois_eq_lem_56 ω I₀ I) = 0 := by
  constructor
  · intro h I
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨I, rfl⟩)
  · intro h y hy
    exact matrix_linear_eq_zero_lem_1062 X (by rintro _ ⟨I, rfl⟩; exact h I) hy

end PolynomialRingsNs116

end Corollaries.GeneratedCotangent
