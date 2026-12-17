module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation56

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open Module

theorem finrank_eq_of_submodule_sum_lem {K : Type} [Field K] {n m : ℕ} (N : Submodule K (Fin n → K))
    (e : Fin m → Fin n → K) (σ : Fin m → Fin n) (he : ∀ s, e s ∈ N)
    (h_step_42657 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_step_26873 : ∀ v ∈ N, v = ∑ s, v (σ s) • e s) : finrank K N = m := by
  let f : N →ₗ[K] (Fin m → K) := (LinearMap.funLeft K K σ).comp N.subtype
  have hinj : Function.Injective f := by
    intro v w h
    have h' : ∀ s, (v : Fin n → K) (σ s) = (w : Fin n → K) (σ s) := fun s => congrFun h s
    apply Subtype.ext
    rw [h_step_26873 v v.2, h_step_26873 w w.2]
    simp only [h']
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨∑ s, c s • e s, N.sum_mem fun s _ => N.smul_mem _ (he s)⟩, ?_⟩
    funext s'
    simp [f, LinearMap.funLeft_apply, Finset.sum_apply, h_step_42657]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
  {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs2798 ρ} {Z : AuxNs455 k r}

namespace AuxNs455

theorem finrank_linear_map_eq_of_derivation_lem {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (aux_sym_8683 : ∀ I, Z.aux_sym_177 ω I₀ I = (Matrix.of fun i p => Z.aux_sym_198 ω (I i) (δ p)).det)
    (aux_sym_1515 : ∀ a p, Z.aux_sym_198 ω a (δ p) = Z.aux_sym_177 ω I₀ (Function.update I₀ p a)) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (he : ∀ s a q, ∑ p, e s p * δ p (Z.aux_sym_198 ω a (δ q)) = 0)
    (h_step_42657 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_step_26873 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.aux_sym_198 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s) :
    finrank Z.K ↥(⨅ I, LinearMap.ker (derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ I))) = m := by
  set M := ⨅ I, LinearMap.ker (derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ I)) with hM
  set N := derivationSubmoduleFinsetDef_4 (fun p => δ p) fun aux_sym_6480 : Fin ω.g × Fin Z.n =>
    Z.aux_sym_198 ω aux_sym_6480.1 (δ aux_sym_6480.2) with hN
  have aux_sym_398 : ∀ (X : Derivation ℚ Z.K Z.K) y, X y = ∑ p, δ.equivFun X p * δ p y := by
    intro X y
    rw [← eq_of_derivation_lem_267 y X]
    conv_lhs => rw [← δ.sum_equivFun X]
    simp only [map_sum, map_smul, eq_of_derivation_lem_267, smul_eq_mul]
  have hmem : ∀ X, X ∈ M ↔ δ.equivFun X ∈ N := by
    intro X
    rw [hM, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, eq_of_derivation_lem_267]
    rw [iff_of_derivation_matrix_lem (δ := ⇑δ) aux_sym_8683 aux_sym_1515 X, hN, sum_iff_of_derivation_lem, Prod.forall]
    simp only [aux_sym_398 X]
  have aux_sym_5060 : M.map (δ.equivFun : Derivation ℚ Z.K Z.K →ₗ[Z.K] (Fin Z.n → Z.K)) = N := by
    ext u
    rw [Submodule.mem_map_equiv, hmem, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.finrank_map_eq δ.equivFun M, aux_sym_5060]
  exact finrank_eq_of_submodule_sum_lem N e σ (fun s => sum_iff_of_derivation_lem.2 fun aux_sym_6480 => he s aux_sym_6480.1 aux_sym_6480.2)
    h_step_42657 fun u hu => h_step_26873 u fun a q => sum_iff_of_derivation_lem.1 hu (a, q)

end AuxNs455

end AuxNs3019.AuxNs4389
