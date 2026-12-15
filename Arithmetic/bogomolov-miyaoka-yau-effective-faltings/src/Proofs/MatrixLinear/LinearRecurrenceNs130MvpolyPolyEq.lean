import Proofs.ArtinGalois.LinearRecurrenceNs130PolynomialRings1144

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem mvpoly_poly_eq_zero_lem_108 (IsIntegralExistsPred : MvpolyPolyCoeffStruct46) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (x x' : A →ₐ[ℂ] ℂ) (m n δ : ℕ),
      Module.rank ℂ (A ⧸ RingHom.ker x ^ m * RingHom.ker x' ^ n) = (δ + 1 : ℕ) → ({x, x'} : Set _).ncard < δ →
      Subalgebra.toSubmodule (IsSumEqPred36 (RingHom.ker x ^ m * RingHom.ker x' ^ n)) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ RingHom.ker x ^ m * RingHom.ker x' ^ n := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := ncard_le_lem_16 e ψ hψ
  obtain ⟨a, ha⟩ := polynomial_rings_prop_lem_1144 K₀ hK s
  refine ⟨a, fun x x' m n δ hr hδ hsup β hβ => ?_⟩
  obtain ⟨K₁, matrix_linear_mem_lem_1702, hx⟩ := hS {x, x'} (toFinite _)
  have hle : ∀ y, MatrixLinearNs2140 e K₀ y → MatrixLinearNs2140 e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have h_mem_hyp_2074 := submodule_abs_mem_of_ideal_lem (hle _ h₁) (matrix_linear_prop_lem_1850 (hle _ h₁) (fun i j => hle _ (hm i j))
    x x' (hx x (by simp)) (hx x' (by simp)) m n)
  refine IsIntegralExistsPred ι A e K₀ K₁ {w | w ∈ IsSumEqPred36 (RingHom.ker x ^ m * RingHom.ker x' ^ n) ∧ MatrixLinearNs2140 e K₁.toSubfield w}
    s i₀ a δ ha (fun w hw => hw.2) (matrix_linear_mem_lem_1702.trans_lt (by exact_mod_cast hδ))
    (by rw [h_mem_hyp_2074, submodule_eq_of_ideal_lem_4 hr]) (by rw [h_mem_hyp_2074, hsup]) ?_
  rw [h_mem_hyp_2074]
  exact ideal_submodule_abs_mem_lem_4.2 ⟨β, hβ⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
