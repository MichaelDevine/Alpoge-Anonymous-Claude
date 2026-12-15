import Proofs.PolynomialRings.BPolynomialRings1212
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs14.B
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 MvPolynomial PureShimura.ConvexMeasureNs1604
open PureShimura.PolynomialRingsNs2190 (matrix_linear_eq_of_mvpoly_poly_lem_112)
open PureShimura.TensorLiouvilleNs16.T (mvpoly_poly_tot_deg_iff_lem_10)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 matrixMatrixDef_106 coeff_deg_sum_mem_lem CoreArithmeticNs226 CoreArithmeticNs812 IsArtinGaloisExistsPred334 AbelianHeightsNs314 IsMultiplicativeSpectrumPoint convex_measure_le_lem_54)
variable {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} {x x' : T.X}
  {d M N a j p w : ℕ} {A : Subgroup T.G} {v : CoreArithmeticNs226 p} {i : Fin (C.r 3)} {y y' : IsPolynomialRingsEqPred490 D'.n ℝ} {F : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ} {V : ValuationSubring ℂ}

theorem val_exists_lem_46 {ι : Type} [Fintype ι] (b : ι → T.R) (fx : ∀ I, b I ∈ T.polynomial_rings_exists_lem m.Γ) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    IsPrimeValExistsPred4 fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.ArtinGaloisNs1088 V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose N hN using fun c : m.χ => m.sum_mem_of_ideal_lem_10 m.op.1 _ (Set.range_subset_iff.2 fx) (SchemesCurvesNs450 _).one_mem
    (fun x q => let ⟨I, z⟩ := n x; absurd (q _ ⟨I, rfl⟩) z) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_12162 fun I => matrix_linear_mem_lem_318 m (fx I)) (matrix_linear_eq_lem_12162 fun c => matrix_linear_eq_lem_12162 fun I => matrix_linear_eq_lem_386 m (a c I))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => by_contra fun q => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x)] at this
  have s := fun I => m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) V (m.artin_galois_mem_lem_456 z) (j ⟨c, k⟩ I)
  exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => by_contra fun r => q ⟨I, (val_mem_lem_88 (s I) (m.artin_galois_mem_lem_456 z _ (i I))
    ((mvpoly_poly_tot_deg_iff_lem_10 V (mul_mem (s I) (m.artin_galois_mem_lem_456 z _ (i I)))).2 r)).2⟩).ne this
theorem polynomial_rings_eq_lem_1834 (sp : IsArtinGaloisExistsPred296) (m : T.MatrixLinearNs1644) : IsPrimeValExistsPred4 fun p V => SchemesCurvesNs.ArtinGaloisNs636 m V p :=
  let ⟨K, π, s, d, k⟩ := sp T m; matrix_linear_eq_of_prime_val_lem_2 (k K le_rfl d.1).2 fun _ _ hp _ g => ⟨hp, K, π, s, d, g⟩
theorem mvpoly_poly_eq_lem_1030 {f} (k : f ∈ m.A V ⊤) (dg : T.PolynomialRingsNs64 j f) :
    ∃ P : MvPolynomial m.κ V, P.IsHomogeneous j ∧ ∀ x, T.ev x f = aeval (fun i => T.ev x (m.z i)) P := by
  classical
  obtain ⟨P, e⟩ := m.core_arithmetic_le_lem_2526 (S := (aeval (R := V) fun i x => T.ev x (m.z i)).range.toSubring.comap (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))
    (fun c q => ⟨.C ⟨c, q⟩, (aeval_C _ _).trans (_root_.funext fun x => ((T.ev x).commutes c).symm)⟩) (fun i => ⟨X i, aeval_X _ _⟩) k
  have q : ∀ x c (r : V), aeval (fun i => T.ev x (m.z i)) (monomial c r) = r * T.ev x (m.prod_eq_lem_2 c) := fun x c r => by
    simp [aeval_monomial, MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod]
  refine ⟨_, homogeneousComponent_isHomogeneous j P, fun x => (coeff_sum_eq_lem_46 (a := fun c : P.support => (P.coeff c).1) (b := fun c => m.prod_eq_lem_2 c) dg
    (fun x => ?_) x).trans ?_⟩
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x (m.prod_eq_lem_2 c)]
    simp only [← q, ← map_sum, ← P.as_sum]
    exact (congrFun e x).symm.trans (artin_galois_eq_of_mvpoly_poly_lem_90 _ P x)
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x ((T.artinGaloisDef_1432 (m.prod_eq_lem_2 c)).coeff j), homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [artin_galois_eq_lem_9866 (m.deg_eq_lem c), Polynomial.coeff_monomial, q]
    split_ifs <;> simp
theorem polynomial_rings_eq_of_mvpoly_poly_lem_432 {h : MvPolynomial _ v.V} (k : h.IsHomogeneous j) (i) : AbelianHeightsNs314 v C 3 i fun y => aeval (fun j => C.θ 3 y j / C.θ 3 y i) h :=
  ⟨fun y q => (aeval_algebraMap_apply ℂ (fun l => (⟨_, q.2.2.1 l⟩ : v.V)) h).symm.subst (motive := (· ∈ v.V)) (Subtype.prop _),
    fun y _ n => ⟨j, _, X i ^ j, k.map (algebraMap _ ℂ), isHomogeneous_X_pow i j, by simp [n], fun y _ n => by
      simp only [map_pow, eval_X, ← matrix_linear_eq_of_mvpoly_poly_lem_112 k, div_mul_cancel₀ _ n, eval_map, ← aeval_def]⟩⟩
namespace CoreArithmeticNs782
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : CoreArithmeticNs782 o α C m v w b) (artin_galois_eq_lem_2278 : IsValSumExistsPred)
include c
theorem artin_galois_eq_lem_10162 (ta : IsIdealExistsPred12) : m.SchemesCurvesNs856 v.V m.Γ := ta T m _ p c.tac_step_4 _ ⟨m.op.1, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  (by rw [Subgroup.relIndex_self]; exact c.tac_step_4.1.not_dvd_one)
theorem polynomial_rings_exists_lem_658 (q : IsMultiplicativeSpectrumPoint v C N j y y') : ∃ x x', IsConvexMeasureExistsPred2 o α x = y ∧ IsConvexMeasureExistsPred2 o α x' = y' :=
  let ⟨_, s, t, _⟩ := q; let ⟨x, e, _⟩ := c.artin_galois_eq_of_fin_place_lem_26 s; let ⟨x', e', _⟩ := c.artin_galois_eq_of_fin_place_lem_26 t; ⟨x, x', e, e'⟩
include artin_galois_eq_lem_2278
theorem val_lt_lem_294 (p0 : 0 < N) (t0 : 3 ∣ N) (IsMvpolyPolyCardExistsPred10 : AbelianHeightsNs314 v C N i F) {S} (l : IsPolynomialRingsIffPred26 o α S A) (s : ∀ γ ∈ S, γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N) (e : ConvexMeasureSitesNs m v.V p A)
    (k : m.ArtinGaloisNs1088 v.V x) (q : CoreArithmeticNs812 v C i (IsConvexMeasureExistsPred2 o α x) ∧ v.V.valuation (F (IsConvexMeasureExistsPred2 o α x)) = 1) : ∃ j, ∃ f ∈ m.B v.V A, T.PolynomialRingsNs64 j f ∧
      v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.ArtinGaloisNs1088 v.V x' → m.WittSubspaceNs42 AlgebraicNumbers x' → v.V.valuation (T.ev x' f) = 1 →
        CoreArithmeticNs812 v C i (IsConvexMeasureExistsPred2 o α x') ∧ v.V.valuation (F (IsConvexMeasureExistsPred2 o α x')) = 1 :=
  let ⟨j, f, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := val_exists_lem_32 artin_galois_eq_lem_2278 e (c.polynomial_rings_eq_lem_74 p0 t0 IsMvpolyPolyCardExistsPred10 l fun γ r _ => matrix_linear_eq_lem_13756 p0 t0 IsMvpolyPolyCardExistsPred10 (s γ r)) k (c.val_eq_lem_80 k q.1) q.2
  ⟨j, f, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, fun x' r t u => (core_arithmetic_le_lem_3792 x' r t u).imp_left (c.artin_galois_ne_zero_of_abs_lem r)⟩
theorem polynomial_rings_eq_lem_48 (fr : ConvexMeasureStruct12) (ta : IsIdealExistsPred12) (p1 : 0 < M) (t1 : 3 ∣ M) (l₀ : ConvexMeasureCellNs8 o α M m.Γ) (p0 : 0 < N) (t : M ∣ N)
    (l : IsPolynomialRingsIffPred26 o α (convex_measure_le_lem_54 v D' N j) A) (measurableDef_2 : m.SchemesCurvesNs856 v.V A) : (∀ y y', IsMultiplicativeSpectrumPoint v C M 0 y y' → ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, IsMultiplicativeSpectrumPoint v C N j (arithmeticAction γ y) y') ∧
      (∀ y, ∀ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, IsMultiplicativeSpectrumPoint v C N j (arithmeticAction γ y) y → γ ∈ convex_measure_le_lem_54 v D' N j) ∧ ∀ y y', IsMultiplicativeSpectrumPoint v C N j y y' → IsMultiplicativeSpectrumPoint v C M 0 y y' := by
  have le := polynomial_rings_le_lem_1242 l₀ t l
  have s0 := c.polynomial_rings_eq_lem_3776 p1 t1 artin_galois_eq_lem_2278 (polynomial_rings_lt_lem_64 l₀) le_rfl (c.artin_galois_eq_lem_10162 ta)
  have s1 := c.polynomial_rings_eq_lem_3776 p0 (t1.trans t) artin_galois_eq_lem_2278 l le measurableDef_2
  have op := (c.core_arithmetic_prop_lem_12 p0 l).2.1
  refine ⟨fun y y' q => ?_, fun y γ k q => ?_, fun y y' q => ?_⟩
  · obtain ⟨x, x', rfl, rfl⟩ := c.polynomial_rings_exists_lem_658 q
    obtain ⟨s, s', k⟩ := (s0 _ _).1 q
    obtain ⟨B, r, u⟩ := m.matrix_le_lem_144 op
    obtain ⟨g, z, k⟩ := (fr T m _ p c.tac_step_4 B).2 u _ _ k
    exact ((l₀ g).1 z).imp fun γ => And.imp_right fun e => prod_exists_lem_38 e x ▸ (s1 _ _).2 ⟨s, s', T.polynomialRingsDef_124 g s x ▸ matrix_linear_eq_lem_3248 r k⟩
  · obtain ⟨-, x, -, rfl⟩ := c.polynomial_rings_exists_lem_658 q
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o k
    obtain ⟨s, s', q⟩ := (s1 _ _).1 (prod_exists_lem_38 r x ▸ q)
    have z := (l₀ g).2 ⟨γ, k, r⟩
    obtain ⟨n, u⟩ := val_exists_lem_138 q.1
    have core_arithmetic_le_lem_4728 := matrix_linear_mem_lem_2312 q (m.artin_galois_le_lem_568 le (m.core_arithmetic_mem_lem_880 _ n))
    have u' := val_mem_lem_12 core_arithmetic_le_lem_4728 u
    have e : (s' * s⁻¹).1 = (T.ev (s • g • x) (m.z n))⁻¹ * T.ev (s' • x) (m.z n) := by
      rw [eq_inv_mul_iff_mul_eq₀ (core_arithmetic_ne_zero_lem_16 u), schemes_curves_eq_lem_1672, schemes_curves_eq_lem_1672, sum_eq_lem_2526 (m.core_arithmetic_mem_lem_118 n) z, mul_right_comm, ← Units.val_mul, mul_comm s', mul_inv_cancel_left]
    have := matrix_linear_le_of_val_lem q (t := s' * s⁻¹) (t' := 1) (by
      rw [e, Units.val_one, ← inv_mul_cancel₀ (core_arithmetic_ne_zero_lem_16 u')]; exact mul_mem (val_mem_lem_24 core_arithmetic_le_lem_4728 u) (val_mem_lem_80 core_arithmetic_le_lem_4728.2.1)) (by simp only [e, map_mul, map_inv₀, u, u']; simp)
    rw [mul_smul, inv_smul_smul, one_smul, ← T.polynomialRingsDef_124] at this
    obtain ⟨γ', core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := (l g).1 ((fr T m _ p c.tac_step_4 A).1 op le measurableDef_2 g z _ this)
    exact matrix_linear_eq_lem_1364 c.hk.choose_spec (core_arithmetic_le_lem_3670.symm.trans r) ▸ core_arithmetic_le_lem_2850
  · obtain ⟨x, x', rfl, rfl⟩ := c.polynomial_rings_exists_lem_658 q
    exact (s0 _ _).2 (((s1 _ _).1 q).imp fun _ => Exists.imp fun _ => matrix_linear_eq_lem_3248 le)
end CoreArithmeticNs782
section
variable {e : m.κ ≃ (Fin (a + 1) → Fin (C.r 3))} (c : CoreArithmeticNs782 o α C m v 0 fun I => m.z (e.symm I))
include c
theorem norm_integral_eq_of_measurable_lem (q : CoreArithmeticNs812 v C i y) : ∃ x, IsConvexMeasureExistsPred2 o α x = y ∧ m.ArtinGaloisNs1088 v.V x ∧ ∀ I, T.ev x (m.z (e.symm I)) = ∏ l, C.θ 3 y (I l) / C.θ 3 y i := by
  obtain ⟨x, rfl, k⟩ := c.artin_galois_eq_of_fin_place_lem_26 q
  have u := c.val_eq_lem_80 k q
  exact ⟨(Units.mk0 _ (core_arithmetic_ne_zero_lem_16 u))⁻¹ • x, convex_measure_eq_lem_1706 _ _, k.tensor_liouville_prop_lem_2 (by simp [u]), fun I => by
    rw [schemes_curves_eq_lem_1672, (c.vr x).eq q.2.1 I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (core_arithmetic_ne_zero_lem_16 u)]⟩
theorem zmodZmodDef (artin_galois_eq_lem_2278 : IsValSumExistsPred) (ta : IsIdealExistsPred12) (l : ConvexMeasureCellNs8 o α 3 m.Γ) (y y') : IsMultiplicativeSpectrumPoint v C 3 0 y y' ↔ ∃ i, CoreArithmeticNs812 v C i y ∧ CoreArithmeticNs812 v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1 := by
  refine ⟨Exists.imp fun i q => ⟨q.1, q.2.1, fun j => ?_⟩, fun ⟨i, q, q', r⟩ => ?_⟩
  · have IsMvpolyPolyCardExistsPred10 := polynomial_rings_eq_of_mvpoly_poly_lem_432 (v := v) (isHomogeneous_X _ j) i
    simpa only [aeval_X] using q.2.2 _ (by rwa [pow_zero, mul_one]) fun γ k _ => matrix_linear_eq_lem_13756 three_pos dvd_rfl IsMvpolyPolyCardExistsPred10 k.1
  obtain ⟨x, s, k, z⟩ := norm_integral_eq_of_measurable_lem c q
  obtain ⟨x', s', k', z'⟩ := norm_integral_eq_of_measurable_lem c q'
  obtain ⟨-, _, _, _, -, g⟩ := c.tac_step_4
  refine s ▸ s' ▸ c.coprime_exists_of_ideal_lem three_pos dvd_rfl artin_galois_eq_lem_2278 (polynomial_rings_lt_lem_64 l) le_rfl (c.artin_galois_eq_lem_10162 ta) ⟨k, k', fun f t => (m.core_arithmetic_le_lem_2526 (S := (LinearRecurrenceNs138 v.V).comap (combinatorics_graph_eq_lem_5482 x x'))
    (fun a u => ?_) (e.symm.surjective.forall.2 fun I => ?_) (g.core_arithmetic_eq_lem_90 (m.val_exists_lem_148.1 t).1 (m.val_exists_lem_148.1 t).2)).2.2⟩ <;>
      change (T.ev x _, T.ev x' _) ∈ LinearRecurrenceNs138 v.V
  · rw [AlgHom.commutes, AlgHom.commutes]; exact val_mem_lem_80 u
  · rw [z, z', prod_mk_prod]
    exact prod_mem fun _ _ => ⟨q.2.2.1 _, q'.2.2.1 _, r _⟩
theorem core_arithmetic_eq_lem_20708 {f} (k : f ∈ m.A v.V ⊤) (dg : T.PolynomialRingsNs64 j f) : ∃ k h, IsHomogeneous h k ∧ ∀ x, m.ArtinGaloisNs1088 v.V x →
    (CoreArithmeticNs3762.CoreArithmeticNs1252 v C h (IsConvexMeasureExistsPred2 o α x) ↔ v.V.valuation (T.ev x f) = 1) := by
  obtain ⟨P, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := mvpoly_poly_eq_lem_1030 k dg
  obtain ⟨Q, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := polynomialRingsDef_1212 v.V (core_arithmetic_le_lem_4728.rename_isHomogeneous (f := e))
  refine ⟨_, Q, mvpolyPolyDef_950, fun x r => ?_⟩
  have := fun i (q : CoreArithmeticNs812 v C i (IsConvexMeasureExistsPred2 o α x)) => congrArg v.V.valuation (core_arithmetic_eq_lem_9840 (fun l => _ / _) _ _ ((c.vr x).eq q.2.1))
  simp only [aeval_rename, Function.comp_def, e.symm_apply_apply, ← core_arithmetic_le_lem_2850, map_mul, map_pow] at this
  exact ⟨fun ⟨i, q, u⟩ => by rw [this i q, u, c.val_eq_lem_80 r q, one_pow, one_mul], fun u => (c.val_exists_lem_114 r).imp fun i q => ⟨q, by
    rw [← u, this i q, c.val_eq_lem_80 r q, one_pow, mul_one]⟩⟩
end
theorem polynomial_rings_prop_lem_342 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : PureShimura.F.CoreArithmeticNs2540) (mvpolyPolyDef_720 : IsComplexAnalyticExistsPred80) (artin_galois_eq_lem_2278 : IsValSumExistsPred) (matrixDetMatrixDef_20 : IsMatrixExistsPred248) (sp : IsArtinGaloisExistsPred296) (sr : IsMatrixLinearEventuallyPred32) (mvpoly_poly_eq_lem_1986 : IsPolynomialRingsIffPred54)
    (fr : ConvexMeasureStruct12) (ta : IsIdealExistsPred12) : MatrixLinearNs832.IsMvpolyPolyValIffPred2 := by
  intro D C M T o m p0 t0 is
  obtain ⟨d, h⟩ := schemes_curves_mem_lem_272 D
  have e : ∀ x, o.pr x = IsConvexMeasureExistsPred2 (D' := D) o 1 x := fun x => (matrix_linear_ne_zero_lem_240 _).symm
  obtain ⟨T', o', q⟩ := matrixDetMatrixDef_20 D 2 (fun _ => D) (fun _ => C) (fun _ => 1) ![3, M] two_pos
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, three_pos, dvd_rfl⟩, ⟨d, h⟩, p0, t0⟩)
  obtain ⟨m₃, i₃⟩ : ∃ m, Is o' 1 C 3 m := q 0
  obtain ⟨m', i'⟩ : ∃ m, Is o' 1 C M m := q 1
  obtain ⟨A', l', matrixLinearDef_832, -⟩ := (mvpoly_poly_eq_lem_1986 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := polynomial_rings_exists_lem_74 mvpolyPolyDef_720 h i₃
  obtain ⟨A₃, l₃⟩ := matrix_abs_exists_lem_16 (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := combinatorics_graph_ne_zero_lem_314 h p0 t0 is mvpolyPolyDef_720 3 A₃ three_pos dvd_rfl l₃
  simp only [MatrixLinearNs832.IsMatrixLinearExistsPred618, e, Set.mem_setOf_eq]
  refine ⟨fun y k => matrix_linear_exists_lem_1236 h p0 t0 is k.1 (MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C p0 t0 k), matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_4194 (polynomial_rings_eq_lem_1834 sp m) (polynomial_rings_eq_lem_1834 sp m₃))
    (matrix_linear_eq_lem_4194 (val_exists_lem_46 (m := m) b (fun I g k => (dg I).2 g ((l₃ g).2 (((is.core_arithmetic_eq_of_matrix_lem_476 g).1 k).imp fun _ => And.imp_left fun s => MatrixLinearNs806.core_arithmetic_le_lem_6248 t0 s)))
      fun x => let ⟨l, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (artin_galois_mem_lem_414 (o := o) h x)); ⟨_, ((vr x).matrix_linear_ne_zero_of_matrix_lem_2 l).2 n⟩)
      (matrix_linear_eq_lem_4194 ((sr T' m₃ m').1 1) (Q := fun p _ => ¬ p ∣ A'.relIndex m₃.Γ) ⟨_, Nat.pos_of_ne_zero (m₃.op.2 _ matrixLinearDef_832.op), fun _ _ k _ _ => k⟩)))
    fun p V hp _ ⟨⟨tac_step_4, matrix_linear_prop_of_submodule_val_lem⟩, un, iso, nd⟩ lt => ?_⟩
  replace c₃ := c₃ p ⟨V, lt⟩ matrix_linear_prop_of_submodule_val_lem
  have c : CoreArithmeticNs782 o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, combinatorics_graph_ne_zero_lem_314 h p0 t0 is mvpolyPolyDef_720, tac_step_4, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := matrix_linear_exists_lem_1266 h o' (artin_galois_mem_lem_414 (o := o) h x)
    rw [val_iff_lem_386 h p0 t0 is, ← r, ← val_iff_lem_386 h p0 t0 i', ← c₃.polynomial_rings_eq_lem_4404]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨tac_step_4, fun x => (c.polynomial_rings_eq_lem_4404 x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l measurableDef_2 => ?_⟩
  · obtain ⟨j, f, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := c.val_lt_lem_294 artin_galois_eq_lem_2278 three_pos dvd_rfl (polynomial_rings_eq_of_mvpoly_poly_lem_432 hP i) (S := D.core_arithmetic_eq_of_matrix_lem_476 M) is.core_arithmetic_eq_of_matrix_lem_476 (fun _ s => MatrixLinearNs806.core_arithmetic_le_lem_6248 t0 s)
      ⟨tac_step_4, m.op.1, le_rfl, c.artin_galois_eq_lem_10162 ta⟩ r s
    exact ⟨j, f, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, fun x' r t u => ⟨i, core_arithmetic_le_lem_3792 x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := polynomial_rings_exists_lem_74 mvpolyPolyDef_720 h is
    exact ⟨zmodZmodDef (z p _ tac_step_4) artin_galois_eq_lem_2278 ta is.core_arithmetic_eq_of_matrix_lem_476, fun _ _ => core_arithmetic_eq_lem_20708 (z p _ tac_step_4)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : IsPolynomialRingsIffPred26 o 1 (convex_measure_le_lem_54 ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := polynomial_rings_le_lem_1242 is.core_arithmetic_eq_of_matrix_lem_476 (Dvd.intro _ rfl) l
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := c.polynomial_rings_eq_lem_48 artin_galois_eq_lem_2278 fr ta p0 t0 is.core_arithmetic_eq_of_matrix_lem_476 p1 (Dvd.intro _ rfl) l measurableDef_2
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := c₃.polynomial_rings_eq_lem_48 artin_galois_eq_lem_2278 fr ta three_pos dvd_rfl i₃.core_arithmetic_eq_of_matrix_lem_476 p0 t0 (polynomial_rings_lt_lem_64 l') (ta _ _ _ _ matrix_linear_prop_of_submodule_val_lem _ matrixLinearDef_832 nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => core_arithmetic_le_lem_2850 y γ (core_arithmetic_eq_lem_9840 y γ k (core_arithmetic_le_lem_3670 _ _ s)).1 s⟩, c.polynomial_rings_eq_lem_3776 p1 (t0.mul_right _) artin_galois_eq_lem_2278 l le measurableDef_2, fun i F IsMvpolyPolyCardExistsPred10 x =>
    c.val_lt_lem_294 artin_galois_eq_lem_2278 (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) IsMvpolyPolyCardExistsPred10 l (fun _ s => MatrixLinearNs806.core_arithmetic_le_lem_6248 (mul_dvd_mul_right t0 N) s.1)
      ⟨tac_step_4, (c.core_arithmetic_prop_lem_12 p1 l).2.1, le, measurableDef_2⟩⟩
  obtain ⟨γ, k, s⟩ := mvpolyPolyDef_950 _ _ s
  obtain ⟨γ', k', s⟩ := core_arithmetic_le_lem_4728 _ _ s
  exact ⟨γ' * γ, mul_mem (MatrixLinearNs806.core_arithmetic_le_lem_6248 t0 k') k, (WittSubspaceNs26.core_arithmetic_eq_lem_24950 γ' γ y).symm ▸ s⟩

end PureShimura.MatrixLinearNs14.B
