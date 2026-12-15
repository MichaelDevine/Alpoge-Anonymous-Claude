import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.PolynomialRings.PolynomialRingsNs1772CoreArithmeticEq
import Proofs.MatrixLinear.CoreArithmeticNs2768FinrankExistsCard
import Proofs.PolynomialRings.MatrixLinearNs176ExistsMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1486
open MvPolynomial IntermediateField Set Module UniformBounds
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open DynamicalSetting (ArtinGaloisStruct462)
section
variable {k F L K σ ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K]
omit [Field k] [Field F] [Algebra F L] [Algebra k K] in
theorem val_le_lem_4 (φ : K →+* L) (O : ValuationSubring L) {a b : K} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)
theorem matrix_linear_prop_lem_1660 [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : ArtinGaloisNs1316 z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (x : ι → K) (c : ℤ) {m : ℕ} {g : K}
    (h : ∀ O, MatrixLinearRingNs4 k O → ArtinGaloisNs1958 D O m g (ht x O ^ c)) (O : ValuationSubring L) (IsConvexMeasureLePred102 : MatrixLinearRingNs4 F O) : ArtinGaloisNs1958 D' O m (φ g) (ht (φ ∘ x) O ^ c) := by
  have := IsConvexMeasureLePred102.1
  rcases CoreArithmeticNs2768.IsCombinatoricsGraphLtPred14 φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [CoreArithmeticNs2768.matrix_linear_ne_zero_lem_760 φ cm, show IsDerivExistsPred14 D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, mul_one,
      show ht (φ ∘ x) O = 1 from le_antisymm (val_iff_lem_104 le_rfl fun i => (O.valuation_le_one_iff _).2 (t _)) (artin_galois_le_lem_100 _ _), one_zpow]
    exact (O.valuation_le_one_iff _).2 (t g)
  obtain ⟨u, p, q⟩ := h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ IsConvexMeasureLePred102.2 c'⟩
  obtain ⟨β, b, -, e⟩ := val_exists_lem_122 x (O.comap φ)
  have e' : O.valuation (φ β) = ht (φ ∘ x) O := by
    refine le_antisymm ?_ (val_iff_lem_104 ?_ fun i => val_le_lem_4 φ O ((val_le_lem_190 x _ i).trans e.ge))
    · rcases b with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact artin_galois_le_lem_100 _ _
      · exact val_le_lem_190 (φ ∘ x) O i
    · simpa only [map_one] using val_le_lem_4 φ O (a := 1) (b := β) (by rw [map_one, e]; exact artin_galois_le_lem_100 _ _)
  rw [← e, ← map_zpow₀, ← map_pow, ← map_mul] at q
  refine ⟨φ ∘ u, p, ?_⟩
  rw [CoreArithmeticNs2768.matrix_linear_ne_zero_lem_760 φ cm, ← e']
  simpa only [map_mul, map_zpow₀, map_pow] using val_le_lem_4 φ O q
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)
theorem finrank_submodule_le_lem_2 (U : Submodule k K) (h : U.FG) : finrank F (Submodule.span F (j '' U)) ≤ finrank k U := by
  haveI : Module.Finite k U := Module.Finite.iff_fg.2 h
  obtain ⟨B⟩ : Nonempty (Basis (Fin (finrank k U)) k U) := ⟨finBasis k U⟩
  have le : Submodule.span F (j '' U) ≤ Submodule.span F (range fun i => j (B i)) := Submodule.span_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    have := congrArg (fun a : U => j a) (B.sum_repr ⟨g, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  haveI := FiniteDimensional.span_of_finite F (finite_range fun i => j (B i))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
theorem matrix_linear_eq_lem_2878 (h : adjoin F (range j) = ⊤) {z : ι → K} (e : adjoin k (range z) = ⊤) : adjoin F (range (j ∘ z)) = ⊤ :=
  top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun _ =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩))) trivial)))
end
theorem matrix_linear_eq_lem_3632 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) : UniformPoints2.IsPolynomialRingsEqPred352 := by
  rintro matrix_linear_eq_lem_7470 ⟨c, cc, h⟩
  refine ⟨c, cc, fun s k _ _ matrixMatrixDef_222 K _ _ ge n hn z D l u n0 f top ⟨P, P0, MatrixLinearNs1610, CoreArithmeticNs2170⟩ ⟨convexMeasureDef_642, u0, det_eq_lem_344, convex_measure_eq_lem_7024⟩ _ => ?_⟩
  have := submoduleDef_248 ArtinGaloisStruct462 k
  have : Countable ArtinGaloisStruct462 := PolynomialRingsNs1772.card_exists_lem_96 ℚ ArtinGaloisStruct462
  have : Countable k := by
    obtain ⟨T, hT⟩ := id matrixMatrixDef_222
    have := PolynomialRingsNs1772.mvpoly_poly_card_iff_lem_2 (F := ArtinGaloisStruct462) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := ArtinGaloisStruct462) (E := k)).surjective.countable
  obtain ⟨e⟩ := PolynomialRingsNs1772.IsCoreArithmeticEqPred10 k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K f.fg ℂ
  have top' := matrix_linear_eq_lem_2878 j fr.1 top
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (MatrixLinearNs176.ArtinGaloisStruct2 fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => matrix_linear_prop_lem_1660 (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (MatrixLinearNs176.val_mem_lem j f.tb f.dual f'.dual) z a
  refine h s L (sum_iff_lem_44.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans MatrixLinearNs1610, ?_⟩ ⟨convexMeasureDef_642, (map_ne_zero j).2 u0, fun O d => ?_, fun b matrix_linear_eq_lem_4104 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [CoreArithmeticNs2170, map_zero])
  · exact (up (-1) l u (fun O d => (det_eq_lem_344 O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [core_arithmetic_eq_lem_20596 k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (finrank_submodule_le_lem_2 j _ (matrix_linear_eq_lem_10882 k K f.fg (Fin n) _ D f _).1).trans (convex_measure_eq_lem_7024 b matrix_linear_eq_lem_4104)
  · obtain ⟨g, matrixLinearDef_936, hg⟩ := matrix_linear_eq_lem_7470 k K f.fg (Fin n) _ D f matrixMatrixDef_222 l convexMeasureDef_642 ((Submodule.ne_bot_iff _).2 ⟨u, submodule_iff_lem_30.2 fun O d => (det_eq_lem_344 O d).mono (inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 matrixLinearDef_936, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (artin_galois_le_lem_3564 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end UniformPoints2.ArtinGaloisNs1486
