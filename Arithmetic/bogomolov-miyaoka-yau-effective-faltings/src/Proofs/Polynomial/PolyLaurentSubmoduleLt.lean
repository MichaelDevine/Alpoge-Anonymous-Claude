import Proofs.IntermediateField.IntermediateFieldPolyLaurentExists

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_9777 (aux_sym_7835 : auxDef_8943) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (x x' : A →ₐ[ℂ] ℂ) (m n δ : ℕ),
      Module.rank ℂ (A ⧸ RingHom.ker x ^ m * RingHom.ker x' ^ n) = (δ + 1 : ℕ) → ({x, x'} : Set _).ncard < δ →
      Subalgebra.toSubmodule (auxDef_8697 (RingHom.ker x ^ m * RingHom.ker x' ^ n)) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ RingHom.ker x ^ m * RingHom.ker x' ^ n := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := intermediate_field_alg_hom_le_of_poly_lem e ψ hψ
  obtain ⟨a, ha⟩ := aux_exists_lem_320 K₀ hK s
  refine ⟨a, fun x x' m n δ hr hδ hsup β hβ => ?_⟩
  obtain ⟨K₁, aux_sym_6778, hx⟩ := hS {x, x'} (toFinite _)
  have hle : ∀ y, AuxNs5205 e K₀ y → AuxNs5205 e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have h_step_26873 := submodule_subalgebra_eq_of_ideal_lem (hle _ h₁) (ring_hom_of_alg_hom_complex_lem_3 (hle _ h₁) (fun i j => hle _ (hm i j))
    x x' (hx x (by simp)) (hx x' (by simp)) m n)
  refine aux_sym_7835 ι A e K₀ K₁ {w | w ∈ auxDef_8697 (RingHom.ker x ^ m * RingHom.ker x' ^ n) ∧ AuxNs5205 e K₁.toSubfield w}
    s i₀ a δ ha (fun w hw => hw.2) (aux_sym_6778.trans_lt (by exact_mod_cast hδ))
    (by rw [h_step_26873, subalgebra_complex_eq_of_ideal_lem hr]) (by rw [h_step_26873, hsup]) ?_
  rw [h_step_26873]
  exact alg_hom_complex_iff_of_ideal_lem.2 ⟨β, hβ⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
