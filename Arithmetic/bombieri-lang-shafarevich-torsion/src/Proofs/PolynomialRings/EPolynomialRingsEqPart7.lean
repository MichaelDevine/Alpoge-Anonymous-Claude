import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.EffectiveFormMvpolyPolyEq

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm
open Filter hiding map

namespace ProjectiveVarieties.E
theorem polynomial_rings_eq_lem_6906 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred82 → IsArtinGaloisSubsetPred → ValAbsStruct10 → AbelianHeightsStruct52 → IsMatrixLinearExistsPred146 → CompleteVarieties IsAbelianHeightsExistsPred236 := by
  rintro o polynomial_rings_exists_lem_684 gi subsetLogPrice prod_eq_of_matrix_sum_lem tr fib ⟨s, N, n, d, a, b, e, T, G, y, g₀⟩
  by_cases h : ∀ e, ConvexMeasureNs14 n d a b e G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ u => (hk (u k le_rfl)).elim⟩
  by_cases matrixLinearDef_184 : 0 < a ∧ 0 < b
  swap
  · exact ⟨0, fun _ u => (matrixLinearDef_184 u).elim⟩
  by_cases gc : IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 y) (N - (n + 1)) e (idealMatrixDetDef G)
  swap
  · exact ⟨0, fun _ _ _ u => (gc u).elim⟩
  have polynomial_rings_eq_lem_2166 := (gi s N n d a b G (h 0).2.1).2 h
  obtain ⟨K, _, _, _, z, rfl, top⟩ := ArtinGaloisNs714.gen y
  have en : ∀ S : Set K, 0 ∈ S → Set.range z ⊆ S → artinGaloisDef_934 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' S := by
    rintro S s0 l _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, s0, map_zero _⟩
    · exact ⟨z i, l ⟨i, rfl⟩, rfl⟩
  obtain ⟨F, polynomial_rings_iff_lem_218⟩ : ∃ F : PolynomialRingsNs1434 s N K, map (algebraMap K ℂ) F = idealMatrixDetDef G := by
    choose c _ hc using fun α => en Set.univ trivial (Set.subset_univ _) (gc.1 α)
    refine ⟨∑ α ∈ (idealMatrixDetDef G).support, monomial α (c α), ?_⟩
    simp only [map_sum, map_monomial, hc]
    exact (as_sum _).symm
  suffices ∀ᶠ k in atTop, ∀ E, ∃ p ≤ k, ∃ τ : Fin p → ℂ, IsInjSumExistsPred E k (algebraMap K ℂ ∘ z) τ ∧ ConvexMeasureNs1152 k (idealMatrixDetDef G) (algebraMap K ℂ ∘ z) τ from
    this.exists.imp fun k u E _ _ _ => u E
  rw [← polynomial_rings_iff_lem_218] at polynomial_rings_eq_lem_2166 gc ⊢
  have matrixLinearDef_936 := ((o.val_fld_1050 s N n d a b K F).2 ℂ _).1 polynomial_rings_eq_lem_2166
  obtain ⟨p, m, τ, π, g, polynomial_rings_eq_lem_3548, linear_recurrence_eq_lem_96, ga, fr⟩ := fib s N n d a b K F {Set.range z} matrixLinearDef_184.1 matrixLinearDef_184.2 matrixLinearDef_936 (Set.finite_singleton _) fun T t O _ l => by
    subst t
    exact ⟨F, 1, (subsetLogPrice s N _ d e K ℂ _ F matrixLinearDef_936.matrix_linear_eq_zero_lem_420).2 O _ (en O (zero_mem O) l) gc, (o.matrixSumMatrixDef_20 s N _ _).1.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e1 : matrixSumMatrixDef_20 (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (matrixSumMatrixDef_20 g.val (map (algebraMap K _) F)) := by
    rw [((o.matrixSumMatrixDef_20 s N _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((polynomial_rings_exists_lem_684.sized _ ℂ (algebraMap K ℂ ∘ z) _).2 (ArtinGaloisNs714.mvpoly_poly_exists_of_ideal_prime_lem (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ ArtinGaloisNs714.convex_measure_mem_lem_12 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (ArtinGaloisNs714.fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, WittSubspaceNs1056 b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((polynomial_rings_exists_lem_684.sized _ ℂ (algebraMap K ℂ ∘ τ) _).2 (ArtinGaloisNs714.mvpoly_poly_exists_of_ideal_prime_lem ψ (fun a => hψ ▸ ArtinGaloisNs714.convex_measure_mem_lem_12 ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, prod_eq_of_matrix_sum_lem _ K p m z τ π top polynomial_rings_eq_lem_3548 linear_recurrence_eq_lem_96 fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with k l c u v E
  exact ⟨p, l, _, (tr _ K ℂ _ E k p z _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e1, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end ProjectiveVarieties.E
