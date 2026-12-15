module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGalois240

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module

theorem finrank_eq_of_submodule_sum_lem {K : Type} [Field K] {n m : ℕ} (N : Submodule K (Fin n → K))
    (e : Fin m → Fin n → K) (σ : Fin m → Fin n) (he : ∀ s, e s ∈ N)
    (h_step_hyp_48218 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_mem_hyp_2074 : ∀ v ∈ N, v = ∑ s, v (σ s) • e s) : finrank K N = m := by
  let f : N →ₗ[K] (Fin m → K) := (LinearMap.funLeft K K σ).comp N.subtype
  have hinj : Function.Injective f := by
    intro v w h
    have h' : ∀ s, (v : Fin n → K) (σ s) = (w : Fin n → K) (σ s) := fun s => congrFun h s
    apply Subtype.ext
    rw [h_mem_hyp_2074 v v.2, h_mem_hyp_2074 w w.2]
    simp only [h']
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨∑ s, c s • e s, N.sum_mem fun s _ => N.smul_mem _ (he s)⟩, ?_⟩
    funext s'
    simp [f, LinearMap.funLeft_apply, Finset.sum_apply, h_step_hyp_48218]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
  {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {ω : ArtinGaloisHelpersNs4 ρ} {Z : PolynomialRingsNs116 k r}

namespace PolynomialRingsNs116

theorem matrix_linear_prop_of_matrix_det_lem_20 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (log_height_finrank_le_lem_62 : ∀ I, Z.artin_galois_eq_lem_56 ω I₀ I = (Matrix.of fun i p => Z.sum_eq_lem_32 ω (I i) (δ p)).det)
    (zmodDef_48 : ∀ a p, Z.sum_eq_lem_32 ω a (δ p) = Z.artin_galois_eq_lem_56 ω I₀ (Function.update I₀ p a)) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (he : ∀ s a q, ∑ p, e s p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0)
    (h_step_hyp_48218 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_mem_hyp_2074 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.sum_eq_lem_32 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s) :
    finrank Z.K ↥(⨅ I, LinearMap.ker (matrixLinearDef_494 (Z.artin_galois_eq_lem_56 ω I₀ I))) = m := by
  set M := ⨅ I, LinearMap.ker (matrixLinearDef_494 (Z.artin_galois_eq_lem_56 ω I₀ I)) with hM
  set N := submoduleDef_194 (fun p => δ p) fun artin_galois_le_lem_2152 : Fin ω.g × Fin Z.n =>
    Z.sum_eq_lem_32 ω artin_galois_le_lem_2152.1 (δ artin_galois_le_lem_2152.2) with hN
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (X : Derivation ℚ Z.K Z.K) y, X y = ∑ p, δ.equivFun X p * δ p y := by
    intro X y
    rw [← submodule_eq_lem_184 y X]
    conv_lhs => rw [← δ.sum_equivFun X]
    simp only [map_sum, map_smul, submodule_eq_lem_184, smul_eq_mul]
  have hmem : ∀ X, X ∈ M ↔ δ.equivFun X ∈ N := by
    intro X
    rw [hM, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, submodule_eq_lem_184]
    rw [artin_galois_iff_of_matrix_det_lem (δ := ⇑δ) log_height_finrank_le_lem_62 zmodDef_48 X, hN, sum_iff_lem_50, Prod.forall]
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_12 X]
  have mvpoly_poly_coeff_eq_lem_106 : M.map (δ.equivFun : Derivation ℚ Z.K Z.K →ₗ[Z.K] (Fin Z.n → Z.K)) = N := by
    ext u
    rw [Submodule.mem_map_equiv, hmem, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.finrank_map_eq δ.equivFun M, mvpoly_poly_coeff_eq_lem_106]
  exact finrank_eq_of_submodule_sum_lem N e σ (fun s => sum_iff_lem_50.2 fun artin_galois_le_lem_2152 => he s artin_galois_le_lem_2152.1 artin_galois_le_lem_2152.2)
    h_step_hyp_48218 fun u hu => h_mem_hyp_2074 u fun a q => sum_iff_lem_50.1 hu (a, q)

end PolynomialRingsNs116

end Corollaries.GeneratedCotangent
