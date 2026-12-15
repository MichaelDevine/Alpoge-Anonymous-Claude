import Proofs.CoreArithmetic.CoreArithmeticNs1206CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs1206DiffEq52

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 AbelianHeightsNs314 CoreArithmeticNs1252 ConvexMeasureNs58 IsValExistsPred)
open Filter Topology
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {T T' : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {m' : T'.MatrixLinearNs1644} {M r p : ℕ} {Δ : Subgroup T.G} {x : T.X} {y : T'.X} {t : ℂˣ}
  {V : ValuationSubring ℂ}

theorem polynomial_rings_exists_lem_664 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem tower (matrixDetMatrixDef_20 : IsMatrixExistsPred248) (C : D.LinearRecurrenceNs6) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) : ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644), Is o 1 C M m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := matrixDetMatrixDef_20 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => M) one_pos fun _ =>
    ⟨⟨1, one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩, M0, LinearRecurrenceNs110⟩
  ⟨T, o, h 0⟩
theorem artin_galois_le_of_val_lem (lv : F.CanonicalHeights) (is : Is o 1 C M m) (g : PolynomialRingsNs712 o (IsArtinGaloisExistsPred490 D r M) Δ) : m.Γ ≤ Δ := fun a h => (g a).2 (by
  have e : ∀ a ∈ m.Γ, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat a = matrixMatrixDef_106 γ.1 := fun a h => by simpa using (is.core_arithmetic_eq_of_matrix_lem_476 a).1 h
  obtain ⟨γ, k, e1⟩ := e a h
  obtain ⟨γ', -, e2⟩ := e _ (inv_mem h)
  obtain ⟨d, -, h1, β, h2, h3, h4, -⟩ := (o.inj.2 _).1 ⟨a, rfl⟩
  obtain rfl : β = o.mat a⁻¹ := left_inv_eq_right_inv h3 (by rw [← map_mul, mul_inv_cancel, map_one])
  choose A hA using (((lv D M).1 γ).1 k).2
  refine ⟨⟨0, one_pos, h1, _, h2, h3, h4, fun i j => by simp [e1, e2]⟩, 0, of A, Matrix.ext fun i j => ?_⟩
  simpa [e1, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hA i j))
theorem matrix_linear_exists_of_prime_lem_12 (matrix_linear_eq_lem_6756 : IsCoprimeMemPred6) {S} (al : CoreArithmeticNs3762.IsPrimeExistsPred136 S) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (is : Is o 1 (S.C D) M m) (hr : r.Prime) :
    ComplexAnalyticNs6 fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, ArtinGaloisNs3002 D D (r ^ j) (o.mat η)) → CoreArithmeticNs2718 m v.V Δ := by
  obtain ⟨N, MatrixLinearNs996, h⟩ := al D D
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (prime_eq_lem_224 (matrix_linear_eq_lem_6756 _ _ _ _ o m M0 LinearRecurrenceNs110 is)) (core_arithmetic_mem_lem_370 D.n hr.pos)) (core_arithmetic_mem_lem_186 MatrixLinearNs996)) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a (h p hp c v).2.1 _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem matrix_linear_exists_lem_872 (M0 : 0 < M) (is : Is o 1 C M m) (i) : D.ComplexAnalyticNs154 fun y => T.ev (o.sec y) (m.z i) := ((o.polynomial_rings_iff_lem_218 M 1 _ M0).2
  ⟨1, 1, fun _ => m.z i, fun _ => ⟨m.matrix_linear_mem_lem_1776 i, fun a γ h e => m.core_arithmetic_mem_lem_118 i a ((is.core_arithmetic_eq_of_matrix_lem_476 a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩).1.1
variable (L : MatrixLinearNs2280 T T')
theorem ArtinGaloisStruct12 (ry : m'.WittSubspaceNs42 AlgebraicNumbers y) (convexMeasureDef_866 : m.WittSubspaceNs42 AlgebraicNumbers x) (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), m'.WittSubspaceNs42 AlgebraicNumbers (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨a, a0⟩ := L.polynomial_rings_iff_lem_290 y
  obtain ⟨i, i0⟩ := prod_ne_zero_lem_6 m x
  have w := L.ev.2 a 1 _ (m.matrix_linear_mem_lem_1776 i)
  have g : T'.ev y (L.lam a (m.z i)) ≠ 0 := by
    obtain ⟨u, rfl⟩ := h 1
    rw [schemes_curves_eq_lem_1672, one_smul] at i0
    exact w.2 y ▸ mul_ne_zero (pow_ne_zero _ a0) (right_ne_zero_of_mul i0)
  have matrix_linear_eq_lem_4104 := Nat.mul_pos L.ev.1 one_pos
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (m.z i) / T'.ev y (L.lam a (m.z i))) matrix_linear_eq_lem_4104
  have s1 : s ∈ AlgebraicNumbers := mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (e ▸ div_mem (convexMeasureDef_866 i) (linear_recurrence_le_lem ry _))).of_pow matrix_linear_eq_lem_4104)
  lift s to ℂˣ using (ne_zero_pow matrix_linear_eq_lem_4104.ne' (e ▸ div_ne_zero i0 g)).isUnit
  obtain ⟨u, rfl⟩ := h s
  refine ⟨s, u, a, fun k => schemes_curves_eq_lem_1672 s y k ▸ mul_mem s1 (ry k), mul_right_cancel₀ (right_ne_zero_of_mul (schemes_curves_eq_lem_1672 u _ i ▸ i0)) ?_, rfl⟩
  rw [← schemes_curves_eq_lem_1672, ← pow_one (L.s a _), ← w.2, show T'.ev (s • y) _ = _ from w.1 s y, e, div_mul_cancel₀ _ g]
theorem absDef_16 (u0 : IsArtinGaloisEqPred1428) (G : ArtinGaloisNs636 m' V p) {I₁ τ} (c : IsMvpolyPolyPropPred34 m' V y I₁ τ) {a} (e : t.1 = L.s a y) (I : MatrixLinearNs1568 m) {κ : ℂˣ} (hx : t • L.l y = κ • x)
    {W : Submodule ℂ (Fin (T.n + 1) → ℂ)} (hW : ∀ k, (fun b => coeff (.single k 1) (τ (L.lam a (m.z (I b))))) ∈ W) :
    (fun b => T.ev x (m.z (I b))) ∈ W ∧ ∀ (γ : ℂ → T'.X) (β : ℂ → T.X), γ 0 = y → β 0 = x →
      (∀ j f, T'.PolynomialRingsNs64 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) → (∀ i, DifferentiableAt ℂ (fun s => T.ev (β s) (m.z i)) 0) →
      (∀ᶠ s in 𝓝 0, ∃ u : ℂˣ, L.l (γ s) = u • β s) → (fun b => deriv (fun s => T.ev (β s) (m.z (I b))) 0) ∈ W := by
  have k : ∀ γ : ℂ → T'.X, γ 0 = y → (∀ j f, T'.PolynomialRingsNs64 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) →
      (fun b => deriv (fun s => T'.ev (γ s) (L.lam a (m.z (I b)))) 0) ∈ W := fun γ g d => by
    convert W.sum_mem fun k (_ : k ∈ Finset.univ) => W.smul_mem (deriv (fun s => T'.ev (γ s) (m'.z (I₁ k))) 0) (hW k) using 2 with b
    simp only [matrix_eq_lem_36 u0 G c g d (L.lam a _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have w := fun i => L.ev.2 a 1 _ (m.matrix_linear_mem_lem_1776 i)
  have v : ∀ i, T'.ev y (L.lam a (m.z i)) = κ * T.ev x (m.z i) := fun i => by rw [mvpoly_poly_ideal_mem_lem_26 L e, hx, schemes_curves_eq_lem_1672]
  have d : ∀ j f, T'.PolynomialRingsNs64 j f → HasDerivAt (fun s => T'.ev (Units.mk0 _ (Complex.exp_ne_zero s) • y) f) (j * T'.ev y f) 0 := fun j f h => by
    simpa [show ∀ s, T'.ev (s • y) f = _ from (h · y)] using ((Complex.hasDerivAt_exp 0).fun_pow j).mul_const (T'.ev y f)
  have r : (fun b => T.ev x (m.z (I b))) ∈ W := (W.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos L.ev.1 one_pos).ne') κ.ne_zero)).1 (by
    convert k _ (by simp) fun j f h => (d j f h).differentiableAt using 2 with b
    rw [(d _ _ (w _).1).deriv, v, ← mul_assoc]; rfl)
  refine ⟨r, fun γ β g g' d d' ev => ?_⟩
  obtain ⟨i, i0⟩ := prod_ne_zero_lem_6 m x
  refine (W.smul_mem_iff (mul_ne_zero κ.ne_zero i0)).1 ?_
  convert W.add_mem (W.smul_mem (T.ev x (m.z i)) (k γ g d)) (W.smul_mem (κ * deriv (fun s => T.ev (β s) (m.z i)) 0 -
    deriv (fun s => T'.ev (γ s) (L.lam a (m.z i))) 0) r) using 1
  funext b
  have := EventuallyEq.deriv_eq (f := fun s => T'.ev (γ s) (L.lam a (m.z i)) * T.ev (β s) (m.z (I b)))
    (f₁ := fun s => T'.ev (γ s) (L.lam a (m.z (I b))) * T.ev (β s) (m.z i)) (ev.mono fun s ⟨u, h⟩ => by simp only [(w _).2, h, schemes_curves_eq_lem_1672]; ring)
  rw [deriv_fun_mul (d _ _ (w _).1) (d' _), deriv_fun_mul (d _ _ (w _).1) (d' _), g, g', v, v] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem matrix_linear_eq_lem_8890 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) (lv : F.CanonicalHeights) (tm : ConvexMeasureNs1604.IsIdealExistsPred12) (schemes_curves_eq_lem_2736 : IsIdealExistsPred8) : IsArtinGaloisEqPred426 := by
  intro matrixDetMatrixDef_20 core_arithmetic_exists_lem_408 mvpoly_poly_ideal_mem_lem_2 _ u0 sub inj combinatorics_graph_eq_zero_of_mvpoly_poly_lem cp coeff_nat_deg_sum_mem_lem_24 matrix_linear_mem_lem_1216 core_arithmetic_eq_lem_19024 prod_mem_of_submodule_lem_12 schemes_curves_eq_lem_4032 artin_galois_le_lem_1608 polynomial_rings_prop_lem_342 matrix_linear_iff_lem_120 matrix_linear_eq_lem_2624 finrank_det_le_of_submodule_matrix_lem ext polynomial_rings_eq_lem_4250 matrix_linear_eq_lem_6756 S al D c 𝔱 M T o m abs_lt_lem_418 M0 LinearRecurrenceNs110 is
  have := (matrix_linear_iff_lem_120 D c 𝔱 abs_lt_lem_418).2.1.to_subtype
  refine core_arithmetic_eq_of_prime_lem_18 (matrix_linear_prop_of_prime_lem_28 (R := fun (U : {U | IsFinrankEqZeroPred c 𝔱 U}) r _ => IsSubmoduleExistsPred92 (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_) fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_step_hyp_8978, φ, z, l⟩ := finrank_det_le_of_submodule_matrix_lem D c 𝔱 U abs_lt_lem_418 rk
  obtain ⟨T₁, o₁, m₁, h_eq_hyp_6804⟩ := tower matrixDetMatrixDef_20 (S.C D₁) three_pos dvd_rfl
  obtain ⟨ρ⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem _ _ l.one.1
  obtain ⟨T', m', e, L, can, lp, artin_galois_prop_lem_1672⟩ := polynomial_rings_eq_lem_4250 _ _ _ _ o m M0 LinearRecurrenceNs110 is _ _ _ _ o₁ m₁ three_pos dvd_rfl h_eq_hyp_6804 _ z l.mvpoly_poly_le_of_submodule_lem.1
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (artin_galois_le_lem_1608 _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_eq_hyp_6804) (core_arithmetic_mem_lem_186 three_pos)) fun r _ hr ⟨den, matrix_linear_le_lem_238⟩ x polynomialRingsDef_452 convexMeasureDef_866 I => ?_
  have c1 : c = submoduleMatrixMatrixDef_2 (φ.map Int.cast) *ᵥ D₁.y₀ + z := diff_matrix_exists_lem_2 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, polynomial_rings_eq_of_mvpoly_poly_lem_1356, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.WittSubspaceNs42 AlgebraicNumbers y ∧ o₁.pr (e.x y) = D₁.y₀ ∧ t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (polynomial_rings_prop_lem_342 _ _ _ _ o₁ m₁ three_pos dvd_rfl h_eq_hyp_6804).1 _ (matrix_linear_iff_lem_120 _ _ _ l.one.1.1).1
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := ArtinGaloisStruct12 L (m' := m') (y := y) (fun i => by rw [e.finrankDef_12.1, (e.act y).2.2]; exact r1 _) convexMeasureDef_866 fun t =>
      (o.im.2 _ _).1 (by rw [lp, (e.act y).1, polynomial_rings_exists_lem_664, p1, polynomialRingsDef_452, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, polynomial_rings_exists_lem_664, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := core_arithmetic_exists_lem_998 (core_arithmetic_exists_lem_408 T' m' can) ((mvpoly_poly_ideal_mem_lem_2 T' m' m').2 y ry)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _,
    by rintro _ ⟨k, rfl⟩ b; exact (coeff_nat_deg_sum_mem_lem_24 _ _ _ _ G₀ y I₁ τ₁ c₀).1 ry _ _, ?_, ?_⟩
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c abs_lt_lem_418.1.1).1.trans polynomialRingsDef_452.symm)
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := absDef_16 L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, polynomial_rings_lt_lem_158, k, rfl⟩)
    · exact abelianHeightsDef_260
    obtain ⟨w₁, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := diff_mem_lem ch artinGaloisDef_260 IsNormAbsLtPred l a polynomial_rings_lt_lem_158 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans polynomial_rings_eq_of_mvpoly_poly_lem_1356.symm)
    refine complexAnalyticDef_38 (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, matrix_linear_eq_lem_4104, h']))
      (congrArg _ polynomial_rings_lt_lem_158) (fun j f d => ?_) (fun i => diff_eq_lem_52 (matrix_linear_exists_lem_872 M0 is i) a.2.1 (diff_eq_lem_36 a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (polynomial_rings_eq_lem_4406 _ (artin_galois_prop_lem_1672 j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, polynomial_rings_exists_lem_664, e.x.apply_symm_apply, (o₁.sc _ (mvpoly_poly_eq_lem_1986 s u).1).1, (o.sc _ (a.2.1 s u)).1, diff_matrix_exists_lem_2, (mvpoly_poly_eq_lem_1986 s u).2])
  obtain ⟨A, abelianHeightsDef_64, coreArithmeticDef_1330⟩ := m'.polynomial_rings_lt_lem_186 fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := c₀.2.1
  obtain ⟨Δ₁, -, g₁, -⟩ := (matrix_linear_eq_lem_2624 _ _ _ _ o₁ m₁ three_pos dvd_rfl h_eq_hyp_6804).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (fun t => matrix_linear_le_lem_238 t.dvd) M0
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (prime_eq_lem_224 (polynomial_rings_prop_lem_342 _ _ _ _ o m M0 LinearRecurrenceNs110 is).2) (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_10130 (core_arithmetic_exists_lem_408 T₁ m₁ o₁.can.1)) (core_arithmetic_eq_lem_10130 (core_arithmetic_exists_lem_408 T' m' can))))
    (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_10130 (prod_mem_of_submodule_lem_12 T T' m m' L).1) (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_10130 (cp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_eq_hyp_6804)) (core_arithmetic_eq_lem_10130 ((mvpoly_poly_ideal_mem_lem_2 T m m).2 x convexMeasureDef_866)))))
    (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_10130 ((mvpoly_poly_ideal_mem_lem_2 T' m' m').2 y ry)) (core_arithmetic_eq_lem_14050 (val_lt_lem_224 (linear_recurrence_le_lem ry (complexAnalyticDef_2 m' u I₁)) fun t => by simp [t] at core_arithmetic_eq_lem_20322)
      (core_arithmetic_mem_lem_186 (Nat.pos_of_ne_zero (m'.op.2 A abelianHeightsDef_64.op))))) (core_arithmetic_eq_lem_14050 (matrix_linear_exists_of_prime_lem_12 matrix_linear_eq_lem_6756 al M0 LinearRecurrenceNs110 is hr) (core_arithmetic_eq_lem_14050 (matrix_linear_exists_of_prime_lem_12 matrix_linear_eq_lem_6756 al three_pos dvd_rfl h_eq_hyp_6804 hr) den))))
    fun p v hp ⟨⟨⟨⟨G, matrix_linear_le_of_matrix_lem_2, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, MvpolyPolyStruct20⟩, ⟨CoreArithmeticNs1462, wittMvpolyPolyDef_84, n⟩, K, K₁, den⟩ => ?_
  have polynomial_rings_eq_lem_4404 : ∀ a i y I τ, IsMvpolyPolyPropPred34 m' v.V y I τ → PolynomialRingsNs1006 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (schemes_curves_eq_lem_2736 T' m' _ p G' A abelianHeightsDef_64.op abelianHeightsDef_64.le (tm T' m' _ p G' A ⟨abelianHeightsDef_64.op, abelianHeightsDef_64.le, abelianHeightsDef_64.norm_integral_eq_of_measurable_lem⟩ n)).1 y I τ c _
      (m'.val_exists_lem_148.2 ⟨coreArithmeticDef_1330 (a, i), (m'.val_exists_lem_148.1 (b a _ (m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 _ i)))).2⟩)
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := schemes_curves_eq_lem_4032 _ _ m₁ m' e _ p G₁ G'
  have mvpoly_poly_le_of_submodule_lem : ∀ y' ∈ D.submoduleAbsDef U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.ArtinGaloisNs1088 v.V y ∧ t.1 = L.s a y ∧ m.ArtinGaloisNs1088 v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := matrix_linear_exists_lem_198 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [polynomial_rings_exists_lem_664, lp, (e.act _).1, polynomial_rings_exists_lem_664, e.x.apply_symm_apply, (o₁.sc _ k').1, diff_matrix_exists_lem_2]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f mvpoly_poly_eq_lem_1986 f' polynomial_rings_eq_lem_4406 d d' h matrix_det_eq_lem_252 => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := mvpoly_poly_le_of_submodule_lem y' k
    exact (matrix_linear_le_of_matrix_lem_2 _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : IsMvpolyPolyPropPred34 m' v.V y I₁ τ₁ := ⟨CoreArithmeticNs1462, ⟨u, u1, wittMvpolyPolyDef_84⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.PolynomialRingsNs64 j f → (∀ y I τ, IsMvpolyPolyPropPred34 m v.V y I τ → PolynomialRingsNs1006 v.V (τ f)) → (∀ a, IsInjEqZeroPred m' v.V (L.lam a f)) →
      (∀ y, m.ArtinGaloisNs1088 v.V y → o.pr y ∈ D.submoduleAbsDef U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, IsMvpolyPolyPropPred34 m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f mvpoly_poly_eq_lem_1986 d h matrixLinearDef_216 =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := mvpoly_poly_le_of_submodule_lem _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [val_eq_lem_268 d (witt_subspace_prop_lem_668 h3 P), ← mvpoly_poly_ideal_mem_lem_26 L h2]
      exact (core_arithmetic_eq_lem_19024 T' m' _ p G').1 _ (b a f mvpoly_poly_eq_lem_1986) (matrixLinearDef_216 a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := matrix_linear_mem_lem_1216 T' m' _ p G' y I₁ τ₁ c₁
      rw [← (prod_mem_of_submodule_lem_12 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (core_arithmetic_eq_lem_18812 L sub inj G q polynomial_rings_eq_lem_4404 d h a c₁)).2.1 (matrixLinearDef_216 a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (witt_subspace_exists_lem_2 L sub inj G b q polynomial_rings_eq_lem_4404 core_arithmetic_eq_lem_19024 G' (Δ' := CoreArithmeticNs782 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) MvpolyPolyStruct20
    ((linear_recurrence_eq_lem_228 Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => artin_galois_le_of_val_lem lv h_eq_hyp_6804 g₁ ((e.finrankDef_12.2.1 a).1 k)) CoreArithmeticNs1462 ((linear_recurrence_eq_lem_228 Δ₁).2 y (den Δ₁ _ g₁ polynomial_rings_eq_of_mvpoly_poly_lem_1356 ((f1 y).1 CoreArithmeticNs1462)))
    (f2 cp) ry (IsArtinGaloisLtPred2 (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 d d' h matrix_det_eq_lem_252).elim (fun n => ⟨f, .inl rfl, fn j f mvpoly_poly_eq_lem_1986 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' polynomial_rings_eq_lem_4406 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, polynomial_rings_exists_lem_664, (e.act _).2.1, o.eqv, o₁.eqv, polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356, c1]
    show submoduleMatrixMatrixDef_2 _ *ᵥ _ = _ *ᵥ submoduleMatrixMatrixDef_2 (μ η') *ᵥ _ + _
    rw [mulVec_add, core_arithmetic_eq_of_val_lem_12 l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← PureShimura.L.matrix_eq_lem_2850, ← PureShimura.L.matrix_eq_lem_2850, w]

end PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
