module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGalois240

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
  {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {ω : ArtinGaloisHelpersNs4 ρ} {Z : PolynomialRingsNs116 k r}

namespace PolynomialRingsNs116

private theorem sum_eq_lem_1888 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.sum_eq_lem_32 ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (sum_eq_lem_2372 δ hδ X)

private theorem coeff_sum_mem_lem_34 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.sum_eq_lem_32 ω a X = ∑ p, Z.sum_eq_lem_32 ω (I₀ p) X * Z.sum_eq_lem_32 ω a (δ p) := by
  have h := congrArg (Z.artinGaloisDef_240 ω a) (sum_eq_lem_2372 δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, artin_galois_eq_lem_9282] using h

theorem polynomial_rings_prop_of_sum_lem_10 {deg : h_step_hyp_20042 → ℕ} (h_step_hyp_11380 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed2) (h_step_hyp_4080 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.sum_eq_lem_32 ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (h_mem_hyp_2074 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_step_hyp_14332 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.sum_eq_lem_32 ω a (δ q)) = 0)
    (h_step_hyp_10226 : ∀ i j, Z.sum_eq_lem_32 ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.sum_eq_lem_32 ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.sum_eq_lem_32 ω (I₀ p) (V j) * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0 := fun j a q => by
    rw [← sum_eq_lem_1888 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.sum_eq_lem_32 ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.sum_eq_lem_32 ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.sum_eq_lem_32 ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.sum_eq_lem_32 ω (P i) (δ p), fun _ _ => rfl⟩
  have h_step_hyp_6126 : ∀ j p, Z.sum_eq_lem_32 ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (h_mem_hyp_2074 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have h_coeff_hyp_36 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h_step_hyp_10226 i j, coeff_sum_mem_lem_34 δ hδ (P i) (V j)]
    simp only [hH, h_step_hyp_6126, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_diff_on_diff_hyp_40 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [sum_eq_lem_1888 δ hδ]
    exact h_step_hyp_14332 _ (hu c) s p
  have h_le_hyp_10642 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_diff_on_diff_hyp_40, hV]
  have h_step_hyp_26224 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => matrix_linear_eq_zero_of_matrix_lem_4 (V c) (mul_eq_one_comm.mp h_coeff_hyp_36) (h_le_hyp_10642 c) s j
  have h_step_hyp_39682 : ∀ i j a, V i (Z.sum_eq_lem_32 ω a (V j)) = 0 := fun i j a => by
    rw [coeff_sum_mem_lem_34 δ hδ a (V j)]
    simp [h_step_hyp_6126, Finset.sum_mul, Derivation.leibniz, h_step_hyp_26224, h_diff_on_diff_hyp_40, hV]
  refine ⟨fun i j => ?_, h_step_hyp_39682⟩
  rw [sum_eq_lem_2372 δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← (matrix_linear_mem_lem_1874 k r h_step_hyp_20042 ρ deg h_step_hyp_11380 ω Z h_step_hyp_4080).2.2 hω (I₀ p) (V i) (V j), h_step_hyp_39682, h_step_hyp_39682,
    sub_zero, zero_smul]

end PolynomialRingsNs116

end Corollaries.GeneratedCotangent
