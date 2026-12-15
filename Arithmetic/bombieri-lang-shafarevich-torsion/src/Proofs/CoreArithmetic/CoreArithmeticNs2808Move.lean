import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.PolynomialRings.WittSubspaceNs24AbelianHeightsLe
set_option autoImplicit false

namespace CanonicalHeights.P.CoreArithmeticNs2808
open CanonicalHeights.P.WittSubspaceNs24

theorem move {g : ℕ} {I J G T : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup T] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {y : G → I → Q} (f : SchemesCurvesStruct258 e Λ u H ϑ y)
    (θ : G ≃+ T) (σ : I ≃ J) (x : T → J → Q) (p : ∀ P, ConvexMeasureNs1122 (y P) (x (θ P) ∘ σ)) :
    ∃ u', SchemesCurvesStruct258 e Λ u' H (fun z => ϑ z ∘ σ.symm) x := by
  obtain ⟨u', m⟩ : ∃ u' : AddSubgroup ((Fin g → ℂ) × T), ∀ z a, (z, a) ∈ u' ↔ (z, θ.symm a) ∈ u :=
    ⟨u.comap ((AddMonoidHom.id _).prodMap θ.symm.toAddMonoidHom), fun _ _ => Iff.rfl⟩
  have k : ∀ z, (∃ a, (z, a) ∈ u) → ∃ a, (z, a) ∈ u' := fun z ⟨a, h⟩ => ⟨θ a, (m _ _).2 (by rwa [θ.symm_apply_apply])⟩
  refine ⟨u', ⟨f.base.polynomial_rings_ne_zero_of_matrix_abs_lem, f.base.matrix_linear_iff_of_submodule_lem_24, fun a => (f.base.combinatorics_graph_eq_lem_462 _).imp fun z h => (m z a).2 h, ⟨fun z => ?_, fun a h => ?_⟩,
      fun z n n0 h => k z (f.base.tor z n n0 h)⟩,
    ⟨f.matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180, differentiable_pi.2 fun j => differentiable_pi.1 f.matrix_linear_eq_zero_of_norm_lem_2.diff (σ.symm j),
      fun l hl => (f.matrix_linear_eq_zero_of_norm_lem_2.convex_measure_exists_lem_240 l hl).imp fun χ h => ⟨h.1, fun z => funext fun j => congrFun (h.2 z) (σ.symm j)⟩⟩,
    fun z h => f.ne z (abs_le_of_sum_lem σ h), fun z a h => ?_, fun z w c h => f.inj z w c (abs_le_of_sum_lem σ h), fun z c η h => k z (f.all z c _ (all e σ h))⟩
  · rw [m, map_zero]
    exact f.base.ker.1 z
  · exact θ.symm.map_eq_zero_iff.1 (f.base.ker.2 _ ((m _ _).1 h))
  · obtain ⟨κ, hκ⟩ := f.val z _ ((m _ _).1 h)
    obtain ⟨c, -, hc⟩ := p (θ.symm a)
    rw [θ.apply_symm_apply] at hc
    exact ⟨_, val e σ hκ hc⟩

theorem polynomialRingsDef_42 (mod : ArtinGaloisStruct8) (galois_mem_lem_4 : CoreArithmeticNs4000) (vr : IsSchemesCurvesExistsPred78) (schemes_curves_eq_lem_420 : IsAbelianHeightsExistsPred80) {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D] {k : ArtinGaloisNs220} [NumberField k]
    {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (M : MatrixLinearNs2322 k R β x ξ τ) (e : Q →+* ℂ) :
    ∃ (A : Arithmetic2.AbelianHeights.AbelianVariety k) (_ : AbelianHeightsNs2 A (Fintype.card ι)) (θ : CoreArithmeticNs1034 A ≃+ T), (∀ a, ArtinGaloisNs2824 k (x a) → ∃ P, θ (up A P) = a) ∧
      ∃ (Λ : AddSubgroup (Fin A.dim → ℂ)) (u H ϑ : _), SchemesCurvesStruct258 e Λ u H ϑ x := by
  obtain ⟨L, G, q, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨A, c, θ, σ, h1, h2, -⟩ := vr k ι T x L q.convexMeasureDef_696 q.prop_fld_1972 M.inj (fun y sumDef_200 h => M.cut y sumDef_200 fun p hp => by
    obtain ⟨P, hP⟩ := sum_eq_lem_32 p
    have := hP 1 y
    rw [one_smul, one_pow, one_mul] at this
    exact this.symm.trans (h P fun a c => (hP c _).trans (mul_eq_zero_of_right _ (hp a)))) M.matrix_linear_eq_of_mvpoly_poly_lem_274.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 fun γ a =>
      (galois_mem_lem_4 ι T D k R β x ξ τ M γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩).elim fun ρ h => ⟨ρ a, h a⟩
  obtain ⟨y, Ω, j, Λ, u, E⟩ := schemes_curves_eq_lem_420 k A _ c e
  obtain ⟨H, ϑ, t1, -, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := E.mvpolyPolyDef_720
  obtain ⟨u', f⟩ := move ⟨E.base, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ θ σ x (h1 y E.mvpolyPolySuppDef_10)
  exact ⟨A, c, θ, h2, Λ, u', H, _, f⟩

end CanonicalHeights.P.CoreArithmeticNs2808

theorem CanonicalHeights.P.val_exists_lem_92 (mod : CanonicalHeights.ArtinGaloisStruct8) (galois_mem_lem_4 : CanonicalHeights.CoreArithmeticNs4000) (vr : CanonicalHeights.IsSchemesCurvesExistsPred78) (schemes_curves_eq_lem_420 : CanonicalHeights.IsAbelianHeightsExistsPred80) : CanonicalHeights.IsArtinGaloisExistsPred68 := by
  intro ι T D _ _ _ k R β x ξ τ M e
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, -, -, -, h⟩ := CanonicalHeights.P.CoreArithmeticNs2808.polynomialRingsDef_42 mod galois_mem_lem_4 vr schemes_curves_eq_lem_420 M e
  exact ⟨_, h⟩
