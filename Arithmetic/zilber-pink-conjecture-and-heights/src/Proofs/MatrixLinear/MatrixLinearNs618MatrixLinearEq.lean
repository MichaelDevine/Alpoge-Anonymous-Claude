import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs618CoreArithmeticExists
import Proofs.PolynomialRings.CoreArithmeticNs1206MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs494PrimeCoprimeExists
import Proofs.CoreArithmetic.MatrixLinearNs832CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs832CoreArithmeticEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs2210ArtinGaloisMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs618
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 ContainsSpecialLinear IsArtinGaloisExistsPred334)
open MatrixLinearNs806 (artin_galois_eq_lem_6518 core_arithmetic_eq_lem_21510)
open CoreArithmeticNs1734.K (complex_analytic_iff_lem_66 core_arithmetic_eq_lem_13728 core_arithmetic_eq_lem_21856 core_arithmetic_eq_lem_25606 complex_analytic_prop_lem_10 matrix_iff_lem_14 core_arithmetic_iff_lem_334 core_arithmetic_le_lem_6248)
variable {D : PolynomialRingsNs280} {d M N p j r : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {v : CoreArithmeticNs226 p}
  {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {C : D.LinearRecurrenceNs6} {g η : T.G} {A : Subgroup T.G}
theorem matrix_linear_eq_lem_3440 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (matrix_linear_iff_lem_120 : PureShimuraBounds.M.matrixMatrixDef_282 ℱ) {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {R} (z₀ : PureShimuraBounds.M.CoreArithmeticNs1276 D c 𝔱 R) :
    PureShimuraBounds.M.IsAbsLtPred38 (ℱ (ℱ R)) fun _ v => ∀ δ, SchemesCurvesNs588 v c 𝔱 δ → IsArtinGaloisIffPred112 v.V δ ∧ IsArtinGaloisIffPred112 v.V δ⁻¹ := by
  obtain ⟨e, matrix_linear_le_lem_2338, he⟩ := matrix_linear_iff_lem_120 D c 𝔱 R z₀
  have al := fun i j => PureShimuraBounds.M.bij_iff_lem (matrix_linear_le_lem_2338 i j)
  have b := z₀.2.1
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.1.1
  let E : CoreArithmeticNs1920 D.n AlgebraicNumbers := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap AlgebraicNumbers ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap AlgebraicNumbers ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap AlgebraicNumbers ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • mvpoly_poly_eq_lem_10 c ∈ core_arithmetic_le_lem 𝔱 := Submodule.smul_mem _ _
    (L.convex_measure_iff_lem_52.2 fun φ => L.matrix_linear_iff_lem_1258.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (PureShimuraBounds.M.matrix_linear_eq_lem_12162 fun q : _ × _ => PureShimuraBounds.M.matrix_linear_mem_lem_436 (matrix_linear_le_lem_2338 q.1 q.2))
    (PureShimuraBounds.M.matrix_linear_eq_lem_12162 fun q : _ × _ => PureShimuraBounds.M.matrix_linear_mem_lem_436 (c := (E⁻¹ q.1 q.2).1) (diffOnDiffProdDef.cont_measurable_matrix_eq_lem (E := of e) matrix_linear_le_lem_2338 F
      ((Fintype.card_fin _).trans_le (z₀.1.2.1.1.trans (diffOnDiffProdDef.polynomial_rings_eq_lem R))) (by omega) q.1 q.2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (coeff_sum_mem_lem_80 δ) (core_arithmetic_eq_of_matrix_lem_304 hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (coeff_sum_mem_lem_80 δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (matrix_linear_eq_lem_11738 δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : CoreArithmeticNs1920 D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, coeff_sum_mem_lem_80 β *ᵥ e k = l • e k) → IsArtinGaloisIffPred112 V β := fun β h x wittSubspaceDef_836 IsNormNormLePred i => by
    obtain ⟨a, IsIntegralExistsPred, rfl⟩ : ∃ a : IsPolynomialRingsEqPred490 D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap AlgebraicNumbers ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (wittSubspaceDef_836 t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact (congrArg _ (IsNormNormLePred c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (IsIntegralExistsPred k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, artin_galois_exists_lem_996 (core_arithmetic_eq_lem_21856 hk)]
theorem matrix_linear_eq_lem_9304 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (scheme_eq_lem_284 : IsMatrixLinearLtPred68) (matrix_linear_iff_lem_120 : PureShimuraBounds.M.matrixMatrixDef_282 ℱ) : PureShimuraBounds.M.IsCoprimeExistsPred16 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, LinearRecurrenceNs110, is, _, _⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.sd.1
  refine ⟨fun r N U => ?_, PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef R D.n M0) fun p V hp _ al lt N j c => ⟨polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    matrix_linear_eq_of_prime_coprime_lem is M0 hp c, ?_, fun d η A' cd h l g a => matrix_linear_mem_of_coprime_lem_4 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_3440 diffOnDiffProdDef matrix_linear_iff_lem_120 b) (PureShimuraBounds.M.coprime_mem_lem M0)) fun p V hp _ ⟨matrix_linear_eq_lem_7212, matrixDef_390⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := matrixLinearDef_1292 o (IsArtinGaloisExistsPred490 D r N) matrix_linear_eq_lem_11574 (fun _ _ => matrix_linear_eq_lem_2674) fun _ => matrix_linear_eq_lem_11194
    refine (matrixLinearDef_1292 o (IsMatrixMemPred4 r N U) ⟨matrix_linear_eq_lem_11574, by simp, by simp⟩ (fun α β h k => ⟨matrix_linear_eq_lem_2674 h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨matrix_linear_eq_lem_11194 h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((matrix_linear_exists_lem_1436 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (matrix_linear_exists_lem_1436 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, matrix_linear_exists_lem_1436 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (matrix_linear_exists_lem_1436 h.1.1.choose_spec x)
  · rintro rfl coreArithmeticDef_1432 val_iff_lem_160
    have l := matrix_linear_eq_of_prime_coprime_lem (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, h_step_hyp_2702⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p val_iff_lem_160
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (artinGaloisDef_1432 is).1 g.2
    obtain ⟨e, e1, e2⟩ := nat_deg_exists_lem hp (card_sum_le_lem_134 al coreArithmeticDef_1432) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ artin_galois_eq_lem_6518)
    exact e1 (h_step_hyp_2702 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      polynomial_rings_lt_lem_186 (core_arithmetic_exists_lem_1084 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = polynomialRingsDef_2 o (artinGaloisDef_1006 ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have abelianHeightsDef_64 := matrix_linear_eq_of_prime_coprime_lem (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (artinGaloisDef_1432 is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := scheme_eq_lem_284 D d _ (convex_measure_le_lem_54 ⟨V, lt⟩ D (M * N) j) hd (fun _ a => core_arithmetic_le_lem_6248 (LinearRecurrenceNs110.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, core_arithmetic_eq_of_det_lem_16, e, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_298 C (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 hγ)
      (artin_galois_iff_lem_752.1 (matrix_linear_eq_lem_11738 _ a ▸ artin_galois_eq_lem_4190 (core_arithmetic_eq_lem_25606 hk) (artin_galois_iff_lem_752.2 k))), mulVec_mulVec, core_arithmetic_eq_lem_13728 hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := sum_exists_lem_6 abelianHeightsDef_64.1 abelianHeightsDef_64.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, artin_galois_mem_lem_242 w]⟩
  replace w : core_arithmetic_eq_lem_5790 γ.1 = (o.mat δ)⁻¹ * core_arithmetic_eq_lem_5790 κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = core_arithmetic_eq_lem_5790 κ.1 from w, ← core_arithmetic_eq_of_det_lem_16, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨core_arithmetic_exists_lem_1084 hγ fun a b => ?_, (show matrixMatrixDef_106 γ.1 = _ from w) ▸
    card_prop_lem_20 hp.ne_zero hk (matrix_linear_eq_lem_7212 lt _ ty).1 (matrix_linear_eq_lem_7212 lt _ ty).2 (coprime_eq_lem_20 hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := core_arithmetic_exists_lem_394 hk
  obtain ⟨Z', z'⟩ := core_arithmetic_exists_lem_394 (core_arithmetic_eq_lem_25606 hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := CoreArithmeticNs1734.K.matrix_eq_lem_362 (show core_arithmetic_eq_lem_5790 _ = core_arithmetic_eq_lem_5790 _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      core_arithmetic_eq_lem_21856 hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((matrixDef_390.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (core_arithmetic_mem_lem_1012 hκ.1 t s).mul_left _).mul_right _
theorem matrix_linear_eq_lem_3012 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (ta : ConvexMeasureNs1604.IsIdealExistsPred12) (h2 : ConvexMeasureNs1604.IsPolynomialRingsIffPred40) (schemes_curves_eq_lem_2736 : IsIdealExistsPred8) (polynomial_rings_prop_lem_342 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) : PureShimuraBounds.M.IsCoprimeMemPred6 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, LinearRecurrenceNs110, is, _, _⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.sd.1
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (polynomial_rings_prop_lem_342 D C M T o m R z₀).2 (matrixLinearDef_900 D C M T o m R z₀).2.1) fun p V _ _ ⟨matrix_linear_le_of_matrix_lem_2, matrixLinearDef_900⟩ lt polynomial_rings_eq_lem_4404 d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := matrix_linear_le_of_matrix_lem_2 lt
  obtain ⟨k, hk⟩ : ∃ k, ArtinGaloisNs3002 D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := matrixLinearDef_1292 o (fun α => ∃ k, ArtinGaloisNs3002 D D (d ^ k) α) ⟨0, matrix_iff_lem_14 (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ complex_analytic_prop_lem_10 u w⟩) fun _ => .imp fun _ => core_arithmetic_eq_lem_25606
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have coreArithmeticDef_926 := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, h_step_hyp_45886⟩ := matrixLinearDef_900 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, primeDef_258, -⟩ := matrixLinearDef_900 lt _ 0 (coreArithmeticDef_926.pow_left 2)
  have measurableDef_2 := al.elim (fun a => ta T m V p G A l (primeDef_258 rfl (core_arithmetic_lt_lem_556 (core_arithmetic_lt_lem_556 a k) 2))) fun a => a _ A (coreArithmeticDef_926.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (h_step_hyp_45886 _ η' A coreArithmeticDef_926 hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (h_step_hyp_45886 _ η'⁻¹ A coreArithmeticDef_926 (core_arithmetic_eq_of_det_lem_16 o.mat η' ▸ core_arithmetic_eq_lem_25606 hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 measurableDef_2 measurableDef_2 c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ polynomial_rings_eq_lem_4404 _ _ _ hk a, fun a => ?_⟩
    have := polynomial_rings_eq_lem_4404 _ _ _ (core_arithmetic_eq_lem_25606 hk) a
    rwa [← core_arithmetic_eq_of_det_lem_16, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (schemes_curves_eq_lem_2736 T m V p G A l.1 l.2.1 measurableDef_2).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, val_exists_lem_148
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => core_arithmetic_mem_lem_118 m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← artin_galois_exists_lem_764, show a * η' = η' * (η'⁻¹ * a * η') by group, artin_galois_exists_lem_764, core_arithmetic_mem_lem_118 m i _ (c₂ a u)]
end PureShimura.MatrixLinearNs832.MatrixLinearNs618
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 AbelianHeightsNs314 CoreArithmeticNs1252 ConvexMeasureNs58 IsValExistsPred)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : CoreArithmeticNs226 p} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {f f' : T.R}
theorem matrix_linear_exists_of_prime_lem_16 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (matrix_linear_eq_lem_6756 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) (al : PureShimuraBounds.M.IsPrimeExistsPred136 ℱ S) {M R r} (z₀ : PureShimuraBounds.M.Z S R o C M m) (hr : r.Prime) (l : r ≤ R) :
    PureShimuraBounds.M.ComplexAnalyticNs18 (ℱ R) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, ArtinGaloisNs3002 D D (r ^ j) (o.mat η)) → CoreArithmeticNs2718 m v.V Δ := by
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.prime_eq_lem_224 (matrix_linear_eq_lem_6756 _ _ _ _ o m R z₀)) (PureShimuraBounds.M.core_arithmetic_mem_lem_370 diffOnDiffProdDef R D.n hr.pos z₀.sd.2.1.1 l z₀.sd.1)) (PureShimuraBounds.M.prime_eq_lem_224 (PureShimuraBounds.M.matrix_eq_lem_2064 al z₀.eq z₀.sd)))
    fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem matrix_linear_prop_lem_190 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (lv : F.CanonicalHeights) (schemes_curves_eq_lem_2736 : IsIdealExistsPred8) (core_arithmetic_eq_lem_16304 : IsSumIffPred6) (core_arithmetic_eq_lem_19024 : IsValNeZeroPred4) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (al : PureShimuraBounds.M.IsPrimeExistsPred136 ℱ S) (matrixDetMatrixDef_20 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S) (polynomial_rings_prop_lem_342 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S)
    (matrix_linear_eq_lem_2624 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (matrix_linear_eq_lem_6756 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) (matrix_linear_eq_lem_8890 : PureShimuraBounds.M.IsMatrixLinearEqPred400 ℱ S) (h_step_hyp_44524 : PureShimuraBounds.M.IsMatrixLinearEqPred458 ℱ S) (mvpoly_poly_tot_deg_exists_lem_44 : PureShimuraBounds.M.IsCoprimeEqPred ℱ S) : PureShimuraBounds.M.AnalyticSubmoduleStruct (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D c 𝔱 R combinatoricsGraphDef_40 n n0 _
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have abs_lt_lem_418 := combinatoricsGraphDef_40.2.1
  have M0 : 0 < 3 * n := by omega
  have LinearRecurrenceNs110 := dvd_mul_right 3 n
  obtain ⟨T, o, m, z₀⟩ := matrixDetMatrixDef_20.absDef_436 (R := (ℱ R)) rfl (PureShimuraBounds.M.matrix_linear_le_lem_2262 combinatoricsGraphDef_40.1) ⟨M0, LinearRecurrenceNs110, diffOnDiffProdDef.mul R⟩
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (polynomial_rings_prop_lem_342 _ _ _ _ o m _ z₀).1 _ (matrix_linear_iff_lem_120 D c 𝔱 abs_lt_lem_418).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)
  have convexMeasureDef_866 := xs.linear_recurrence_le_lem
  obtain ⟨I, -⟩ := m.core_arithmetic_eq_lem_19028 x
  refine PureShimuraBounds.M.combinatorics_graph_eq_of_prime_abs_lem (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_8890 D _ 𝔱 _ T o m _ combinatoricsGraphDef_40.up z₀) (h_step_hyp_44524 D _ 𝔱 _ T o m _ combinatoricsGraphDef_40.up z₀)) fun r _ hr _ ⟨mvpoly_poly_le_of_submodule_lem, den⟩ => ?_
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 (show 65536 ≤ r by omega)
  choose W _ _ _ mvpoly_poly_le_of_submodule_lem using fun U : {U | IsFinrankEqZeroPred (o.pr x) 𝔱 U} => mvpoly_poly_le_of_submodule_lem U U.2 x rfl xs.up I
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.matrix_linear_prop_of_prime_lem_28 mvpoly_poly_le_of_submodule_lem) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 den (matrix_linear_exists_of_prime_lem_16 diffOnDiffProdDef matrix_linear_eq_lem_6756 al z₀.up hr le_rfl))) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.prime_eq_lem_224 (polynomial_rings_prop_lem_342 _ _ _ _ o m _ z₀).2)
    (PureShimuraBounds.M.prime_eq_lem_224 (matrix_linear_eq_lem_2624 _ _ _ _ o m _ z₀).2.1)) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (mvpoly_poly_tot_deg_exists_lem_44 D _ 𝔱 _ T o m _ combinatoricsGraphDef_40.up z₀) (PureShimuraBounds.M.core_arithmetic_eq_lem_10130 xs.IsConvexMeasureExistsPred2))))
    fun p v hp ⟨⟨mvpoly_poly_le_of_submodule_lem, den, K⟩, ⟨⟨G, matrix_linear_le_of_matrix_lem_2, op, _, op'⟩, matrixLinearDef_900⟩, measurableDef_2, polynomialRingsDef_452⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (matrix_linear_eq_lem_2624 _ _ _ _ o m _ z₀).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl polynomialRingsDef_452
  have top : ∀ η ∈ Δ, IsMatrixMemPred4 r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.matrix_linear_eq_zero_lem_210 D.mem (ext_iff_mulVec.2 fun z => by rw [L.matrix_eq_lem_1910, L.matrix_linear_iff_lem_1120.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : CoreArithmeticNs1920 D.n ℚ → Prop}, (∃ α, IsMatrixMemPred4 r (3 * n) U α ∧ Q α) → ∃ j α, ArtinGaloisNs3002 D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.matrix_linear_iff_lem_1120.2 fun x k => by rw [L.matrix_eq_lem_1910, h x k, neg_zero]), e⟩
  have two : ∀ U, IsFinrankEqZeroPred (o.pr x) 𝔱 U → ∀ A, ConvexMeasureSitesNs m A → m.SchemesCurvesNs856 v.V A → ∀ O O', IsMatrixLinearExistsPred618 v o m A O → IsMatrixLinearExistsPred618 v o m A O' → (∃ y ∈ D.submoduleAbsDef U (o.pr x), y ∈ O) →
      (∃ y ∈ D.submoduleAbsDef U (o.pr x), y ∈ O') → ∃ α, IsMatrixMemPred4 r (3 * n) U α ∧ mvpoly_poly_eq_lem_4 α (o.pr x) ∈ O ∧ mvpoly_poly_eq_lem_4 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (matrix_linear_eq_lem_2624 _ _ _ _ o m _ z₀).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K polynomialRingsDef_452 convexMeasureDef_866 h a ((mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K polynomialRingsDef_452 convexMeasureDef_866 h' a' ((mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := matrix_det_eq_lem_252 K polynomialRingsDef_452 b b' d d' fun t => by
      have i := (schemes_curves_eq_lem_2736 T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).2 Δ j j' g f (val_iff_lem_46 bot_le b) f' (val_iff_lem_46 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K₀ polynomialRingsDef_452 convexMeasureDef_866 (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K₀ polynomialRingsDef_452 convexMeasureDef_866 (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := matrix_det_eq_lem_252 K₀ polynomialRingsDef_452 b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.ArtinGaloisNs1088 v.V z → ⟨f, (core_arithmetic_eq_lem_16304 T m _ p G).1.le b⟩ ∈ m.coreArithmeticDef_62 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (core_arithmetic_eq_lem_19024 T m _ p G).1 f (val_iff_lem_46 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, tac_step_4⟩ := G.2
      exact (tac_step_4.mvpoly_poly_ideal_eq_zero_lem_18.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, matrix_linear_eq_lem_7206 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := matrixLinearDef_900 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, IsMatrixLinearExistsPred618 v o m m.Γ O → IsMatrixLinearExistsPred618 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (val_iff_lem_46 l.2.1)
    exact (two U rk A l (measurableDef_2 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, matrix_linear_eq_lem_7206 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := matrixLinearDef_900 M 0 cp
  have E := measurableDef_2 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K₀ polynomialRingsDef_452 convexMeasureDef_866 (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := matrix_det_eq_lem_252 K₀ polynomialRingsDef_452 b b c c fun t => by
      have b := val_iff_lem_46 bot_le (mul_mem b b)
      have := (core_arithmetic_eq_lem_19024 T m _ p G).1 _ b (((core_arithmetic_eq_lem_19024 T m _ p G).2 Δ x K₀ (artin_galois_le_of_val_lem lv is g) polynomialRingsDef_452 den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩
end PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
namespace PureShimura.MatrixLinearNs228.MatrixLinearNs494
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 WittSubspaceNs24 IsSumEqZeroPred4 IsArtinGaloisExistsPred334)
variable {D : PolynomialRingsNs280} {p M N : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {𝔱 : MatrixLinearNs1520 D.n}
theorem matrix_linear_prop_lem_1624 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (ta : IsMatrixLinearExistsPred460) (div : IsValExistsPred78) (den : MvpolyPolyStruct118) (core_arithmetic_prop_of_prime_lem_8 : MatrixLinearNs832.ConvexMeasureNs1604.IsIdealExistsPred12) (combinatoricsGraphDef_634 : PureShimuraBounds.M.PolynomialRingsNs1868 ℱ S) (nb : PureShimuraBounds.M.ConvexMeasureNs918 ℱ) (tor : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 ℱ)
    (gp : PureShimuraBounds.M.IsPolynomialRingsIffPred ℱ S) (matrix_linear_eq_lem_6756 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) (polynomial_rings_prop_lem_342 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) : PureShimuraBounds.M.DynamicalSetting (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D 𝔱 ρ C M T o m R matrixLinearDef_666 z₀
  obtain ⟨M0, LinearRecurrenceNs110, is, _, _⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.sd.1
  have on := matrixLinearDef_666.1
  obtain ⟨d, x, _, d0, polynomialRingsDef_452, xs, h⟩ := combinatoricsGraphDef_634 D 𝔱 ρ C M T o m R matrixLinearDef_666 z₀
  have r' := xs.linear_recurrence_le_lem
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 LinearRecurrenceNs110 is x polynomialRingsDef_452
  refine PureShimuraBounds.M.combinatorics_graph_eq_of_prime_abs_lem (gp D 𝔱 ρ C M T o m R matrixLinearDef_666 z₀) fun r _ hr _ gp => ?_
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 (show 65536 ≤ r by omega)
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.matrix_linear_eq_lem_5428 (ℱ R))
    (tor D _ 𝔱 (M * d) (ℱ (ℱ R)) (matrixLinearDef_666.abs_lt_lem_418 z₀.sd).up (Nat.mul_pos M0 d0) (diffOnDiffProdDef.mul _))) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_mem_lem_370 diffOnDiffProdDef r D.n hr.pos) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_10130 h)
      (PureShimuraBounds.M.core_arithmetic_eq_lem_10130 (nb D 𝔱 ρ M R z₀.sd matrixLinearDef_666 z₀.convex_measure_le_lem_54))) (PureShimuraBounds.M.prime_eq_lem_224 gp)) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.prime_eq_lem_224 (matrix_linear_eq_lem_6756 D C M T o m R z₀)) (PureShimuraBounds.M.prime_eq_lem_224 (polynomial_rings_prop_lem_342 D C M T o m R z₀).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, abs_ne_zero_lem_140, -, matrix_linear_le_of_matrix_lem_2, -⟩ Δ y matrixLinearDef_1292 polynomial_rings_eq_of_mvpoly_poly_lem_1356 mvpoly_poly_eq_zero_lem_82
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (matrix_linear_prop_lem_2144 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := MatrixLinearStruct50 G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have primeDef_258 : ∀ j, primeDef_258 m m (δ j)⁻¹ ≤ p + 1 := fun j => (CoreArithmeticNs3388.combinatorics_graph_eq_lem_20 hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (complex_analytic_ne_zero_lem_18 D) (mul_one _)
      (Commute.one_left _) (matrix_linear_eq_lem_10276 (by simp) (h' j)))
  have cr : ∀ j, ArtinGaloisNs842 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := prod_ne_zero_lem_6 m (δ j • x)
    have q := schemes_curves_eq_lem_1672 (m := m) t (δ j • x) i
    have q' := schemes_curves_eq_lem_1672 (m := m) (s j) (δ j • x) i
    rw [core_arithmetic_le_lem_1308] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, primeDef_258 j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation sqrtNormIntegralDef⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← artin_galois_eq_lem_146]
    exact div_mem (r' _) (linear_recurrence_le_lem r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ matrixLinearDef_1292 fun j => ⟨matrix_linear_eq_lem_10276 (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have deriv_norm_integral_le_lem_2 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((matrixLinearDef_1292 η).1 (le a)).1
    refine abs_ne_zero_lem_140 (fun _ α c k ⟨_, i⟩ => ?_) _ (prime_coprime_exists_lem hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (matrix_linear_le_of_matrix_lem_2 x').2 (matrix_linear_exists_lem_198 cp x')) g primeDef_258 fun j => ⟨(l j).1, core_arithmetic_prop_of_prime_lem_8 T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (polynomialRingsDef_452.trans polynomial_rings_eq_of_mvpoly_poly_lem_1356.symm)
  refine fun a va => deriv_norm_integral_le_lem_2 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, witt_subspace_prop_lem_668 pt mvpoly_poly_eq_zero_lem_82])
  rwa [T.polynomialRingsDef_124, mul_smul, inv_smul_smul] at this
end PureShimura.MatrixLinearNs228.MatrixLinearNs494
namespace PureShimura.MatrixLinearNs832
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 IsMultiplicativeSpectrumPoint AbelianHeightsNs314 CoreArithmeticNs1252 ArtinGaloisNs1938 ArtinGaloisNs2378 ZetaLSeriesNs44 ConvexMeasureNs58 IsValExistsPred CoprimeValStruct)
theorem matrix_linear_prop_lem_1416 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (h_step_hyp_33620 : AbsStruct34) (hRA : CoreArithmeticNs1730) (h_step_hyp_21180 : matrixMatrixDef_282) (h_step_hyp_11578 : IsPrimeNePred12) (h_step_hyp_49380 : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 ℱ) (h_step_hyp_56832 : PureShimuraBounds.M.IsPrimeLePred38 ℱ S) (h_step_hyp_1230 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S)
    (h_step_hyp_28636 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (h_step_hyp_54570 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (h_step_hyp_4928 : PureShimuraBounds.M.MeasurableAbsStruct ℱ S) (h_step_hyp_41244 : PureShimuraBounds.M.IsMatrixLinearEqPred458 ℱ S) : PureShimuraBounds.M.IsCoprimeEqPred (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D c 𝔱 M T o m R combinatoricsGraphDef_40 z₀
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have val_fld_6034 := combinatoricsGraphDef_40.2.1
  obtain ⟨r, -, hr, -, l, h_eq_hyp_1110⟩ := h_step_hyp_28636.ex (h_step_hyp_41244 D c 𝔱 M T o m R combinatoricsGraphDef_40 z₀) (ℱ R)
  have := diffOnDiffProdDef.mono l
  have h_eq_hyp_5520 := h_step_hyp_56832 D _ M T o m (ℱ (ℱ (ℱ R))) z₀.up c 𝔱 r combinatoricsGraphDef_40.up (h_step_hyp_4928 D _ c 𝔱 R rfl combinatoricsGraphDef_40).up hr (by omega) h_eq_hyp_1110.up
  obtain ⟨x, hxc, xs⟩ := (h_step_hyp_1230 D _ M T o m R z₀).1 c (h_step_hyp_21180 D c 𝔱 val_fld_6034).1 combinatoricsGraphDef_40.2.2.1
  have hxQ := xs.linear_recurrence_le_lem
  have h_compact_hyp_6 := (h_step_hyp_11578 D c 𝔱 val_fld_6034).1
  have hL := h_step_hyp_54570 D _ M T o m R z₀
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 h_eq_hyp_5520 (h_step_hyp_49380 D c 𝔱 3 R combinatoricsGraphDef_40 three_pos (by omega))) (PureShimuraBounds.M.prime_eq_lem_160
    (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (h_step_hyp_1230 D _ M T o m R z₀).2 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 hL.2.1 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (hL.2.2 c 𝔱 combinatoricsGraphDef_40) (PureShimuraBounds.M.prime_eq_lem_202 xs.IsConvexMeasureExistsPred2)))))) ?_
  rintro p v - ⟨⟨hb, ht⟩, hgd, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_log_le_hyp_540, matrix_linear_exists_lem_288⟩ N j A hN hA
  obtain ⟨δ', prop_fld_1140⟩ := ht _ h_compact_hyp_6
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := prop_fld_1140.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_hyp_33620 T m v.V p hgd.1 x).1 matrix_linear_exists_lem_288
  obtain ⟨s, Φ, h_subset_hyp_210, -⟩ := hb δ x I τ prop_fld_1140 hxc hxQ hτ
  obtain ⟨A', hA', h_step_hyp_62280, -⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_170 N j hN
  have h_step_hyp_46682 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst h_step_hyp_46682
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A h_subset_hyp_210 h_step_hyp_62280 (h_log_le_hyp_540 N j A δ hN hA prop_fld_1140)
end PureShimura.MatrixLinearNs832
namespace PureShimura.MatrixLinearNs832
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv WittSubspaceNs24 ContainsSpecialLinear matrixMatrixDef_106 mvpoly_poly_eq_lem_4 IsArtinGaloisExistsPred334)
theorem matrix_linear_prop_lem_724 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (h_step_hyp_33620 : AbsStruct34) (h_step_hyp_23728 : IsCoreArithmeticLePred26) (al : PureShimuraBounds.M.IsPrimeExistsPred136 ℱ S) (h_step_hyp_56832 : PureShimuraBounds.M.IsPrimeLePred38 ℱ S) (h_step_hyp_1230 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (h_step_hyp_28636 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ)
    (h_step_hyp_54570 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (h_step_hyp_4928 : PureShimuraBounds.M.MeasurableAbsStruct ℱ S) (h_step_hyp_34000 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) (h_step_hyp_41244 : PureShimuraBounds.M.IsMatrixLinearEqPred458 ℱ S) (h_step_hyp_42184 : PureShimuraBounds.M.IsCoprimeEqPred ℱ S) (val_fld_4622 : PureShimuraBounds.M.IsMatrixLinearExistsPred440 ℱ S) : PureShimuraBounds.M.IsMeasurableExistsPred (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D 𝔱 T o m x R combinatoricsGraphDef_40 z₀ xs m₀ hm₀ artin_galois_le_lem_818
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have hxQ := xs.linear_recurrence_le_lem
  have h_eq_hyp_6464 := val_fld_4622 D _ 𝔱 R combinatoricsGraphDef_40 m₀ hm₀ artin_galois_le_lem_818
  obtain ⟨r, -, hr, _, l, h_step_hyp_39036, h_le_hyp_5952⟩ := h_step_hyp_28636.ex (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 h_eq_hyp_6464.2 (h_step_hyp_41244 D _ 𝔱 3 T o m R combinatoricsGraphDef_40 z₀)) (ℱ R)
  have := diffOnDiffProdDef.mono l
  have := diffOnDiffProdDef.mul R (a := 3) (c := m₀)
  have h_eq_hyp_5520 := h_step_hyp_56832 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r combinatoricsGraphDef_40.up (h_step_hyp_4928 D _ _ 𝔱 R rfl combinatoricsGraphDef_40).up hr (by omega) h_le_hyp_5952.up
  have hL := h_step_hyp_54570 D _ 3 T o m R z₀
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hR := PureShimuraBounds.M.prime_le_of_abs_lem (b := PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ R) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 h_step_hyp_39036 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 h_eq_hyp_5520 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (h_step_hyp_42184 D _ 𝔱 3 T o m R combinatoricsGraphDef_40 z₀) h_le_hyp_5952)))
  refine ⟨r, by omega, hr, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 hR (PureShimuraBounds.M.matrix_linear_eq_lem_9710 h_eq_hyp_6464.1 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (h_step_hyp_1230 D _ 3 T o m R z₀).2
    (PureShimuraBounds.M.matrix_linear_eq_lem_9710 hL.2.1 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (h_step_hyp_34000 D _ 3 T o m R z₀) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_eq_lem_2064 al rfl combinatoricsGraphDef_40.1) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.prime_eq_lem_202 xs.IsConvexMeasureExistsPred2) (PureShimuraBounds.M.matrix_linear_lt_lem_378 r)))))))) ?_⟩
  rintro p v hp ⟨h_supp_mem_hyp_58, hunr, ⟨hgd, h_step_hyp_4572, -⟩, polynomial_rings_mem_of_mvpoly_poly_lem_170, hkp, matrix_linear_ne_zero_lem_686, matrix_linear_exists_lem_288, hpr⟩
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := h_supp_mem_hyp_58 h1
  have h_step_hyp_5276 : SchemesCurvesNs588 v (o.pr x) 𝔱 δ' := core_arithmetic_prop_lem_2770 hS2.core_arithmetic_eq_lem_18274
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_step_hyp_5276.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_hyp_33620 T m v.V p hgd x).1 matrix_linear_exists_lem_288
  obtain ⟨s, Φ, h_subset_hyp_210, -⟩ := hb δ x I τ h_step_hyp_5276 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, h_subset_hyp_210⟩, ?_⟩⟩
  · intro M' A hM' h_step_hyp_44108 h_step_hyp_24042
    obtain ⟨A', hA', h_step_hyp_62280, -⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_170 M' 0 hM'
    refine h_step_hyp_23728 T m v.V p hgd A A' h_step_hyp_62280 (he M' 0 A' hM' hA') (fun g hg => ?_) h_step_hyp_44108
    obtain ⟨γ, hγ, h_step_hyp_10646⟩ := (hA' g).1 hg
    exact h_step_hyp_24042 g γ (core_arithmetic_le_lem_608 3 M' hγ.1) h_step_hyp_10646
  · intro d g hd h_step_hyp_7586
    exact (hkp matrix_linear_ne_zero_lem_686 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g h_step_hyp_7586 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := matrix_linear_ne_zero_lem_686 d _ _ hdk ((h_step_hyp_4572 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_step_hyp_4572 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl matrix_linear_exists_lem_288⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 hpr.ne), ?_, core_arithmetic_eq_lem_17972 hq⟩
    rw [pow_succ]
    exact core_arithmetic_eq_lem_25432 hj hr.pos
end PureShimura.MatrixLinearNs832
namespace PureShimura.MatrixLinearNs832.ArtinGaloisNs2210
open PureShimura.TensorLiouvilleNs16.T
theorem log_le_of_finrank_lem {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (polynomial_rings_eq_lem_2330 : PureShimuraBounds.M.IsValExistsPred30 ℱ) (nm : PureShimuraBounds.M.combinatoricsGraphDef_78 ℱ S) (h_step_hyp_48926 : PureShimuraBounds.M.IsCoprimeMemPred2 ℱ S) : PureShimuraBounds.M.IsDiscrPrimeValExistsPred (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  classical
  intro D R s₀ IsCoreArithmeticExistsPred526
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 s₀.1
  obtain ⟨𝔱, b⟩ := (polynomial_rings_eq_lem_2330 D R s₀).2 IsCoreArithmeticExistsPred526
  have h := fun p (hp : Nat.Prime p) n => (h_step_hyp_48926 D _ 𝔱 _ b).1 p hp (not_le.1 (mt hp.dvd_factorial.2 n))
  have MatrixLinearNs996 := Nat.factorial_pos (ℱ (ℱ R))
  have l1 := diffOnDiffProdDef.computable_abs_exists_lem (ℱ (ℱ R)) le_rfl
  have := diffOnDiffProdDef.mul (ℱ (ℱ (ℱ R))) (a := 3) (c := (ℱ (ℱ (ℱ R))))
  have sqrtNormIntegralDef := (nm D _ R rfl s₀ 3 PureShimuraBounds.M.norm_abs_le_lem_8).r
  generalize Nat.factorial (ℱ (ℱ R)) = N₀ at h MatrixLinearNs996 l1
  generalize S.C D = C at h sqrtNormIntegralDef ⊢
  refine ⟨N₀ + C.r 3 + 3, by omega, fun y k η hi ⟨val_fld_3528, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have IsCoreArithmeticLtPred24 : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, abelianHeightsDef_526, IsCoreArithmeticEqPred2272, finrank_exists_lem_34⟩ := norm_integral_eq_of_measurable_lem k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [IsCoreArithmeticLtPred24]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [IsCoreArithmeticLtPred24, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp val_fld_3528) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos MatrixLinearNs996 abelianHeightsDef_526, ?_, fun N q O σ u N' q' nd al lt polynomial_rings_eq_lem_5384 _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 MatrixLinearNs996.ne') (Nat.cast_ne_zero.2 abelianHeightsDef_526.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 abelianHeightsDef_526) IsCoreArithmeticEqPred2272).trans_eq ?_)).trans (core_arithmetic_lt_lem_330 _ _ _ val_fld_3528)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have finrankDef_12 := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => prod_mem_lem_162 O F _ (fun i => (hs i).2.1)
    (by rw [← IsCoreArithmeticLtPred24]; exact finrank_exists_lem_34 O (combinatorics_graph_eq_lem_1820 O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (finrankDef_12.ne y hi.1)
  obtain ⟨T, t, MatrixLinearSizeNs⟩ := finrankDef_12.polynomial_rings_prop_of_mvpoly_poly_lem_412 y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => polynomial_rings_eq_lem_5384 x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (artin_galois_mem_lem_808 O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 MatrixLinearSizeNs j m))⟩ mk).1
end PureShimura.MatrixLinearNs832.ArtinGaloisNs2210
