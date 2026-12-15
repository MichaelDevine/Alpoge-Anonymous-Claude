import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2274
open IntermediateField MatrixLinearNs2160.MatrixLinearNs718.J

theorem core_arithmetic_prop_lem_12 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (s0 : UniformBounds.IdealFinrankPrimeStruct) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) : UniformBounds.IsMatrixLinearEqPred912 := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hG fg halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨artinGaloisDef_710, n, z, D, m, g, tb, du, m0, matrixLinearDef_936, abelianHeightsDef_526, r1⟩ := hG
  have hz : ArtinGaloisNs1316 z D := ⟨artinGaloisDef_710, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have al := artin_galois_prop_lem_86 j z tb.isAlgebraic_field halg
  obtain ⟨τ, _, y, hy⟩ := PolynomialRingsStruct100 _ al
  obtain ⟨D', hD, -⟩ := (matrixLinearDef_1116 F L fg τ y hy).1
  obtain ⟨φ, schemesCurvesDef_408, hφ⟩ := s0 k F L K j (Fin n) τ z D y D' hz hD halg
  refine (matrix_linear_mem_of_mvpoly_poly_lem_134 F L fg τ y D' hD (Fin n) (j ∘ z)).2 al m m0 (φ ^ m * j g)
    (mul_ne_zero (pow_ne_zero _ schemesCurvesDef_408) ((map_ne_zero j).2 matrixLinearDef_936)) fun O hO => ?_
  have key : ∀ g', GT.Regular2 D m g' → ∃ v : τ → L, (∀ i, v i ∈ O) ∧
      O.valuation (φ ^ m * j g') ≤ O.valuation (IsDerivExistsPred14 D' v) ^ m := by
    intro g' r
    have ex : ∃ (a : K) (u : Fin n → K), j a ∈ O ∧ (∀ i, j (u i) ∈ O) ∧ g' = a * IsDerivExistsPred14 D u ^ m := by
      rcases artin_galois_mem_lem_396 O hO.1 (j : K →+* L) with h | h
      · refine ⟨g', z, h _, fun i => h _, ?_⟩
        unfold IsDerivExistsPred14
        rw [du, Matrix.det_one, one_pow, mul_one]
      · obtain ⟨a, u, e⟩ := r _ h fun c => by
          show j (algebraMap k K c) ∈ O
          rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
          exact hO.2 _
        exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    obtain ⟨a, u, ha, hu, rfl⟩ := ex
    obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := hφ O hO u hu
    rw [one_mul, pow_one] at h
    refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [map_mul j, map_pow j, mul_left_comm, ← mul_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (pow_le_pow_left' h m)
  show ArtinGaloisNs1958 D' O m _ (max 1 (ArtinGaloisNs3042.valDef_34 O (j ∘ z)))⁻¹
  rcases le_or_gt (ArtinGaloisNs3042.valDef_34 O (j ∘ z)) 1 with c | c
  · obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := key g abelianHeightsDef_526
    exact ⟨v, core_arithmetic_eq_lem_15176, by rwa [max_eq_left c, inv_one, one_mul]⟩
  · obtain ⟨i₀, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ fun i => O.valuation ((j ∘ z) i)
    have e' : ArtinGaloisNs3042.valDef_34 O (j ∘ z) = O.valuation (j (z i)) := e
    obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := key _ (r1 i)
    refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [max_eq_right c.le, le_inv_mul_iff₀ (one_pos.trans c), e', mul_comm, ← map_mul, mul_assoc, ← map_mul]
    exact h

end UniformBounds.ArtinGaloisNs2274
