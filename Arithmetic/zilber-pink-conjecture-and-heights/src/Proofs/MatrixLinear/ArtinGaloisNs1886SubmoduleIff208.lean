import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)

variable {D : PolynomialRingsNs280}

theorem submodule_iff_lem_208 {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ} (h : CoreArithmeticNs2910 D u u') : CoreArithmeticNs2910 D u' u :=
  ⟨fun N N' a b => (h.core_arithmetic_ne_zero_lem_468 N N' a b).symm, fun N a x => (h.matrix_linear_le_of_matrix_lem_2 N a x).symm, fun N a => (h.inv N a).symm⟩

theorem submodule_iff_lem_152 {t z : IsPolynomialRingsEqPred490 D.n ℚ} : z ∈ D.cen (Submodule.span ℚ {t}) ↔ ad D.L ℚ z *ᵥ t = 0 := by
  rw [matrix_linear_iff_lem_1120, matrix_eq_lem_1910, neg_eq_zero]
  refine ⟨fun h => h t (Submodule.mem_span_singleton_self t), fun h x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, h, smul_zero]

theorem matrix_linear_eq_lem_4036 (a b : IsPolynomialRingsEqPred490 D.n ℤ) : matrixLinearDef_2 D (submoduleDef_248 a) (submoduleDef_248 b) = (matrixLinearDef_2 D a b : ℤ) := by
  simp [matrixLinearDef_2, submoduleDef_248, matrix_linear_mem_lem_2370, mulVec, dotProduct]

theorem matrix_linear_iff_of_mvpoly_poly_lem_2 (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (k : K) (abs_exists_lem_148 : PolynomialRingsNs1684) (c1 : SchemesCurvesNs34) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (pc : TensorLiouvilleNs122) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) (core_arithmetic_eq_lem_17194 : IsMatrixLinearEqPred1416) : MatrixLinearNs352 := by
  intro D C σ y u U t y₁ m convexMeasureDef_126 hw p
  obtain ⟨U', -, a1, a2, -, a3⟩ := matrix_linear_le_lem_368 D (matrixLinearDef_1564 C) σ y y u U (c1 D C) m convexMeasureDef_126
  obtain ⟨u', abs_lt_lem_228, -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y u m).1
  have matrix_linear_eq_lem_2250 := core_arithmetic_eq_lem_17194 D C σ y u U m convexMeasureDef_126
  obtain rfl : U = U' := by
    have b := (k D u u' abs_lt_lem_228 _ _ ((k D u u' abs_lt_lem_228 U U' a1).2.1 U U matrix_linear_eq_lem_2250).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x, hx, v, mv, polynomial_rings_le_lem_1128⟩ := a3 y₁ hw
  have IsNormLePred22 : CombinatoricsGraphNs26 v U U := fun N hN a ha => by
    obtain ⟨γ, hγ, e1, e2⟩ := polynomial_rings_le_lem_1128 N hN
    obtain ⟨b, hb, matrix_linear_eq_lem_9940⟩ := matrix_linear_eq_lem_2250 N hN a ha
    refine ⟨γ.1 *ᵥ b, (c2 D U y γ hγ convexMeasureDef_126 e1).1.le ⟨_, hb, (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm⟩, fun i => ?_⟩
    rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
    refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
    · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
    · exact Finset.dvd_sum fun j _ => (matrix_linear_eq_lem_9940 j).mul_left _
  obtain ⟨v', IsMvpolyPolyLtPred22, -⟩ := (m0 D (matrixLinearDef_1564 C) σ y₁ x v mv).1
  obtain ⟨l1, sqrtNormIntegralDef, -⟩ := abs_exists_lem_148 D v v' IsMvpolyPolyLtPred22
  have hd := fun a h => matrix_linear_eq_lem_1488 D (matrixLinearDef_1564 C) σ y₁ x v a (pc D D C C) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', x, v, hx, mv, ⟨(l1 _ _ lt).2.2.2.1 U U IsNormLePred22 p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : CombinatoricsGraphNs26 v (Submodule.span ℚ {submoduleDef_248 t}) (Submodule.span ℚ {submoduleDef_248 t'}) := sqrtNormIntegralDef _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (submodule_iff_lem_208 IsMvpolyPolyLtPred22) _ _ ((k D v' v (submodule_iff_lem_208 IsMvpolyPolyLtPred22) U U ((k D v v' IsMvpolyPolyLtPred22 U U IsNormLePred22).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' IsMvpolyPolyLtPred22 _ _ d1).2.2.2.1).1).1
    have d3 : CombinatoricsGraphNs26 v (U ⊓ D.cen (Submodule.span ℚ {submoduleDef_248 t})) (U ⊓ D.cen (Submodule.span ℚ {submoduleDef_248 t'}) ⊓ D.cen (D.submoduleDef_14 x)) :=
      sqrtNormIntegralDef _ _ fun b hb => by
        have e := submodule_iff_lem_152.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 U U IsNormLePred22 hb.1, submodule_iff_lem_152.2 ?_⟩, (matrix_linear_iff_lem_232 hx.1).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have core_arithmetic_le_lem_3474 := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' IsMvpolyPolyLtPred22 _ _ d3).1)
    exact (matrix_linear_iff_lem_232 hx.1).1 (core_arithmetic_le_lem_3474.ge ⟨ha, submodule_iff_lem_152.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [matrix_linear_eq_lem_4036, matrix_linear_eq_lem_4036] at this
    exact_mod_cast this.symm

end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
