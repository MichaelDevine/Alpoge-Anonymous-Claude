import Proofs.MatrixLinear.JMvpolyPolyIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.J
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.ArtinGaloisNs2080.P
open PureShimura.W (matrix_eq_lem_36 deriv_eq_zero_lem Int CoreArithmeticNs146 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMvpolyPolyExistsPred54 ComplexAnalyticNs18 CoreArithmeticNs40 norm_integral_eq_of_measurable_lem MatrixLinearReductionNs ConvexMeasureGenNs SchemesCurvesNs450 IsMvpolyPolyIdealMemPred8 WittSubspaceNs386 coreArithmeticDef_224 artin_galois_iff_lem_86 IsMatrixMatrixExistsPred24)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem)
open PureShimura.N.CoreArithmeticNs322 (coreArithmeticDef_1116)
open MvPolynomial (eval aeval IsHomogeneous)
open MatrixLinearNs2372.CurveReduction
variable {D : PolynomialRingsNs280} {w k c δ Y : ℕ} {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
abbrev PolynomialRingsNs402 (D : PolynomialRingsNs280) := MvPolynomial (Fin (deriv_eq_zero_lem D + 1)) ℂ

theorem card_exists_lem_92 {G : Type} [Group G] {Γ Λ : Subgroup G} (h : 0 < Γ.relIndex Λ) :
    ∃ Δ : Finset G, Δ.card ≤ Γ.relIndex Λ ∧ (∀ δ ∈ Δ, δ ∈ Λ) ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  classical
  have := Subgroup.index_ne_zero_iff_finite.1 h.ne'
  haveI := Fintype.ofFinite (Λ ⧸ Γ.subgroupOf Λ)
  refine ⟨Finset.univ.image fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm,
    Finset.forall_mem_image.2 fun q _ => (q.out⁻¹).2, fun γ a =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩⁻¹)), ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm
theorem artin_galois_mem_lem_518 {k' : ℕ} (a : CoreArithmeticStepNs2 D Γ 1 k f) (b : CoreArithmeticStepNs2 D Γ 1 k' g) : CoreArithmeticStepNs2 D Γ 1 (k + k') fun x => f x * g x :=
  core_arithmetic_iff_lem_556.2 ⟨(CoreArithmeticNs3660 D).mul_mem (core_arithmetic_iff_lem_556.1 a).1 (core_arithmetic_iff_lem_556.1 b).1, fun γ i y m => by
    simp only [(core_arithmetic_iff_lem_556.1 a).2 γ i y m, (core_arithmetic_iff_lem_556.1 b).2 γ i y m]; ring⟩
theorem submodule_deg_abs_le_lem (a : CoreArithmeticStepNs2 D Γ 1 k f) (n : ℕ) : CoreArithmeticStepNs2 D Γ 1 (n * k) fun x => f x ^ n :=
  core_arithmetic_iff_lem_556.2 ⟨(CoreArithmeticNs3660 D).pow_mem (core_arithmetic_iff_lem_556.1 a).1 n, fun γ i y m => by simp only [(core_arithmetic_iff_lem_556.1 a).2 γ i y m]; ring⟩
theorem sum_mem_lem_1572 {ι : Type} [Fintype ι] {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : ∀ i, CoreArithmeticStepNs2 D Γ 1 k (F i)) (u : ι → ℂ) :
    CoreArithmeticStepNs2 D Γ 1 k fun x => ∑ i, u i * F i x :=
  core_arithmetic_iff_lem_556.2 ⟨artin_galois_lt_of_sum_lem _ fun i => (CoreArithmeticNs3660 D).smul_mem (core_arithmetic_iff_lem_556.1 (a i)).1 _, fun γ i y m => by
    simp only [fun j => (core_arithmetic_iff_lem_556.1 (a j)).2 γ i y m, Finset.mul_sum, mul_left_comm]⟩
theorem combinatorics_graph_le_lem_1354 (l : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : D.ArtinGaloisNs1316 3 k f) : CoreArithmeticStepNs2 D Γ 1 k f := core_arithmetic_iff_lem_556.2 ⟨h.1, fun γ i => h.2 γ (l i)⟩
theorem matrix_linear_eq_lem_336 (cn : IsDiffAbsExistsPred) (l : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : CoreArithmeticStepNs2 D Γ 1 k f) {γ β : matrixLinearDef_768 D.n} (i : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (q : γ * β⁻¹ ∈ Γ) {x} (m : x ∈ D.X) :
    CombinatoricsGraphNs1064.idealIdealDef D γ k f x = CombinatoricsGraphNs1064.idealIdealDef D β k f x := by
  have m' := polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) m
  rw [← inv_mul_cancel_right γ β, ← MatrixLinearNs826.K.core_arithmetic_eq_lem_1752 cn _ i m, CombinatoricsGraphNs1064.idealIdealDef, CombinatoricsGraphNs1064.idealIdealDef, CombinatoricsGraphNs1064.idealIdealDef, (core_arithmetic_iff_lem_556.1 a).2 _ q _ m',
    mul_div_cancel_left₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (l q)) m').1)]

theorem combinatorics_graph_eq_zero_of_poly_lin_indep_lem (fs : ∀ i, D.ArtinGaloisNs1316 3 w (s · i)) {C : ℕ} (d0 : ∀ k j (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ArtinGaloisNs1316 3 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ C * (k + 1) ^ (2 * deriv_eq_zero_lem D + 1))
    (hδ : δ = C * (w * (c + deriv_eq_zero_lem D) + 1) ^ (2 * deriv_eq_zero_lem D + 1)) (h : D.ArtinGaloisNs1316 3 (w * c) f) : ∃ P : Polynomial (PolynomialRingsNs402 D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0 := by
  let t : Fin (δ + 1) × (Fin (deriv_eq_zero_lem D) → Fin (δ + 1)) → Fin (deriv_eq_zero_lem D + 1) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((c + deriv_eq_zero_lem D) * δ - (∑ i, (α.2 i : ℕ) + c * α.1)) fun i => α.2 i)
  have core_arithmetic_eq_lem_17954 : ∀ α, (t α).degree + c * α.1 = (c + deriv_eq_zero_lem D) * δ := fun α => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    exact Nat.sub_add_cancel ((add_le_add ((Finset.sum_le_card_nsmul _ _ δ fun i _ => Nat.lt_succ_iff.1 (α.2 i).2))
      (Nat.mul_le_mul_left c (Nat.lt_succ_iff.1 α.1.2))).trans_eq (by simp; ring))
  have hm := fun α (a : ℂ) => MvPolynomial.isHomogeneous_monomial (d := t α) a rfl
  obtain ⟨a, ha, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent ℂ fun α (x : D.X) =>
      eval (s x) (MvPolynomial.monomial (t α) 1) * f x ^ (α.1 : ℕ) => by
    have := d0 (w * ((c + deriv_eq_zero_lem D) * δ)) _ (fun i x => eval (s x) (MvPolynomial.monomial (t ((Fintype.equivFin _).symm i)) 1) *
      f x ^ (((Fintype.equivFin _).symm i).1 : ℕ)) (fun i => by
        rw [← core_arithmetic_eq_lem_17954 ((Fintype.equivFin _).symm i), mul_add, ← mul_assoc, mul_comm (w * c)]
        exact witt_subspace_eq_lem_688 (polynomial_rings_eq_of_mvpoly_poly_lem_42 fs (hm _ 1)) (polynomial_rings_eq_lem_1772 h _)) (li.comp _ (Fintype.equivFin _).symm.injective)
    have a : w * ((c + deriv_eq_zero_lem D) * δ) + 1 ≤ (w * (c + deriv_eq_zero_lem D) + 1) * (δ + 1) := by nlinarith [Nat.zero_le (w * (c + deriv_eq_zero_lem D))]
    have b := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a _))
    rw [mul_pow, ← mul_assoc, ← hδ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show ((δ + 1) * (δ + 1) ^ deriv_eq_zero_lem D) ^ 2 = (δ + 1) * (δ + 1) ^ (2 * deriv_eq_zero_lem D + 1) by generalize δ + 1 = u; ring] at b
    exact absurd (Nat.le_of_mul_le_mul_right b (by positivity)) (by omega)
  refine ⟨∑ α, Polynomial.monomial α.1 (MvPolynomial.monomial (t α) (a α)), fun z => h0 ?_, Polynomial.natDegree_sum_le_of_forall_le _ _
    fun α _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.1.2), fun x m u => ?_⟩
  · have := congrArg (fun P => (P.coeff α₀.1).coeff (t α₀)) z
    simp only [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single α₀ (fun α _ n => ?_) (by simp)] at this
    · simpa using this
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun r => n (Prod.ext (Fin.ext q) (funext fun i =>
        Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective r) i.succ))))
    · rfl
  · have := congrFun ha ⟨x, m⟩
    rw [Finset.sum_apply] at this
    rw [Polynomial.eval₂_finset_sum, ← mul_zero (u ^ ((c + deriv_eq_zero_lem D) * δ)), ← show _ = (0 : ℂ) from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval₂_monomial, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hm α _), ← core_arithmetic_eq_lem_17954 α, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial]
    ring

section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (PolynomialRingsNs402 D) B] [IsScalarTower ℂ (PolynomialRingsNs402 D) B] [Algebra.IsIntegral (PolynomialRingsNs402 D) B]
  [FaithfulSMul (PolynomialRingsNs402 D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (PolynomialRingsNs402 D) B Q) = eval (t ^ w • s x) Q) (polynomial_rings_lt_lem_158 : 0 < w)
  (matrix_linear_eq_lem_9940 : ∀ k f, CoreArithmeticStepNs2 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : ConvexMeasureCellNs8 D Γ Y)
include e2 in
theorem sum_exists_of_mvpoly_poly_lem_4 {b : B} (h : ∀ x t, ev x t b = t ^ (w * k) * f x) (P : Polynomial (PolynomialRingsNs402 D)) (x : D.X) (t : ℂ) :
    ev x t (Polynomial.aeval b P) = P.eval₂ (eval (t ^ w • s x)) ((t ^ w) ^ k * f x) :=
  (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e2 Q x t) (pow_mul t w k ▸ h x t))
include e1 e2 polynomial_rings_lt_lem_158 matrix_linear_eq_lem_9940 l
theorem convex_measure_eq_lem_120 (matrix_linear_eq_lem_534 : ∀ y ∈ D.X, ∃ f, D.ArtinGaloisNs1316 3 (w * c) f ∧ f y = 1 ∧ ∀ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, x = arithmeticAction γ y)
    (re : ∀ f, D.ArtinGaloisNs1316 3 (w * c) f → ∃ P : Polynomial (PolynomialRingsNs402 D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0) (v : Fin (deriv_eq_zero_lem D + 1) → ℂ) (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ)
    (h : ∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧ ∀ b ∈ T, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (x b).1 = arithmeticAction γ (x a) → b = a) : T.card ≤ δ := by
  classical
  choose F f1 f2 linear_recurrence_eq_lem_228 using fun a : T => matrix_linear_eq_lem_534 _ (x a).2
  have o := core_arithmetic_iff_lem_556.1 (sum_mem_lem_1572 (fun a => combinatorics_graph_le_lem_1354 le_rfl (f1 a)) fun a => a / u a ^ c)
  obtain ⟨b, hb⟩ := matrix_linear_eq_lem_9940 _ _ (combinatorics_graph_le_lem_1354 l.1 o)
  obtain ⟨P, p0, p1, p2⟩ := re _ o
  have i := Algebra.IsIntegral.isIntegral (R := (PolynomialRingsNs402 D)) b
  refine (Finset.card_le_card (t := ((minpoly (PolynomialRingsNs402 D) b).map (eval v)).roots.toFinset) fun a m => Multiset.mem_toFinset.2
    ((Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero).2 ?_)).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_le_of_dvd
        (minpoly.isIntegrallyClosed_dvd i (e1 _ _ fun y t =>
          (sum_exists_of_mvpoly_poly_lem_4 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb P y t).trans ((p2 _ y.2 _).trans (map_zero _).symm))) p0).trans p1))))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u a) polynomial_rings_lt_lem_158
  have := sum_exists_of_mvpoly_poly_lem_4 (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb (minpoly (PolynomialRingsNs402 D) b) (x a) t
  rw [minpoly.aeval, map_zero, ht, ← (h a m).2.1, Finset.sum_eq_single ⟨a, m⟩ (fun a' _ n => mul_eq_zero_of_right _
    ((linear_recurrence_eq_lem_228 a' _ (x a).2 ⟨(u a')⁻¹ * u a, mul_ne_zero (inv_ne_zero (h _ a'.2).1) (h a m).1, by
      rw [mul_smul, ← (h a m).2.1, (h _ a'.2).2.1, inv_smul_smul₀ (h _ a'.2).1]⟩).resolve_right fun ⟨γ, i, q⟩ =>
        n (Subtype.ext ((h _ a'.2).2.2 a m γ i q).symm))) (by simp), f2 ⟨a, m⟩, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (h a m).1)] at this
  exact (Polynomial.eval_map _ _).trans this.symm
theorem nat_deg_le_of_card_lem (lv : F.CanonicalHeights) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) (fs : ∀ i, D.ArtinGaloisNs1316 3 w (s · i))
    (fb : ∀ v (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ), (∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧
      ∀ b ∈ T, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (x b).1 = arithmeticAction γ (x a) → b = a) → T.card ≤ δ) (a : CoreArithmeticStepNs2 D Γ 1 (w * k) f) {b : B}
    (hb : ∀ x t, ev x t b = t ^ (w * k) * f x) : (minpoly (PolynomialRingsNs402 D) b).natDegree ≤ Y * δ := by
  classical
  obtain ⟨r, θ, 𝒯, bs⟩ := poly_prop_of_coeff_lem_4 D 3 three_pos dvd_rfl
  obtain ⟨k₀, wt⟩ : ∃ k, AbelianHeightsNs16.ConvexMeasureNs1494 D 3 θ k := bs.full
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  choose Θ hΘ using fun i => matrix_linear_eq_lem_9940 _ _ (combinatorics_graph_le_lem_1354 l.1 (mvpoly_poly_eq_lem_2286 wt i))
  have h_step_hyp_55546 : ∀ Q x t, ev x t (aeval Θ Q) = eval (t ^ (k₀ + 1) • θ x) Q := fun Q x t =>
    (abelian_heights_eq_of_mvpoly_poly_lem_10 (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => hΘ _ _ _))
  obtain ⟨Δ, d1, d2, d3⟩ := card_exists_lem_92 l.2.1
  have a' : CoreArithmeticStepNs2 D Γ 1 ((k₀ + 1) * (w * k)) fun x => f x * s x 0 ^ (k₀ * k) := by
    rw [show (k₀ + 1) * (w * k) = w * k + k₀ * k * w by ring]; exact artin_galois_mem_lem_518 a (submodule_deg_abs_le_lem (combinatorics_graph_le_lem_1354 l.1 (fs 0)) _)
  obtain ⟨p, -, -, p1, p2⟩ := IsMatrixSumEqPred2 D 3 _ (w * k) _ θ (Δ.image fun β => D.X.restrict (CombinatoricsGraphNs1064.idealIdealDef D β ((k₀ + 1) * (w * k))
    fun x => f x * s x 0 ^ (k₀ * k))) wt (Finset.forall_mem_image.2 fun β q => ⟨_, ((core_arithmetic_eq_lem_1398 cn matrix_linear_le_lem_368 lv D).2.2 β _ _
      (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (d2 β q))).1 (core_arithmetic_iff_lem_556.1 a').1, rfl, fun γ i => let ⟨β', q', r⟩ := d3 _ (mul_mem (d2 β q) i)
        Finset.mem_image.2 ⟨β', q', funext fun x => ((MatrixLinearNs826.K.core_arithmetic_eq_lem_1752 cn β i x.2).trans (matrix_linear_eq_lem_336 cn l.1 a' (d2 _ q') r x.2)).symm⟩⟩)
  replace p1 := matrix_eq_lem_1402 (P := p) fun m => mul_comm (w * k) _ ▸ p1 m
  have core_arithmetic_ne_zero_lem_70 : p.eval₂ (aeval Θ).toRingHom (b * algebraMap (PolynomialRingsNs402 D) B (.X 0) ^ (k₀ * k)) = 0 := e1 _ _ fun x t => by
    obtain ⟨β, q, r⟩ := d3 1 (one_mem _)
    refine (Polynomial.hom_eval₂ p _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ p.eval₂ (RingHom.ext fun Q => h_step_hyp_55546 Q x t)
      ((map_mul (ev x t) _ _).trans ?_)) ((p1 (t ^ (k₀ + 1)) (f x * s x 0 ^ (k₀ * k)) _).trans ((mul_eq_zero_of_right _ ((p2 x _).trans
        (Finset.prod_eq_zero (Finset.mem_image_of_mem _ q) (sub_eq_zero.2 (Eq.trans ?_ (matrix_linear_eq_lem_336 cn l.1 a' (d2 β q) r x.2)))))).trans
          (map_zero _).symm)))
    · rw [map_pow, hb, e2, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
    · rw [CombinatoricsGraphNs1064.idealIdealDef, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn x.2, one_pow, div_one]
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun i => (wt.2 w fun x => s x 0 ^ k₀ * s x i).1 (by rw [add_one_mul]; exact witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_1772 (fs 0) _) (fs i))
  have matrix_linear_ne_zero_lem_334 : ∀ i, algebraMap (PolynomialRingsNs402 D) B (.X 0 ^ k₀ * .X i) = aeval Θ (Q i) := fun i => e1 _ _ fun x t => by
    rw [e2, h_step_hyp_55546, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (witt_subspace_eq_lem_336 i), ← core_arithmetic_exists_lem_182 i x x.2]; simp; ring
  obtain ⟨T, hT, t0⟩ := bs.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ mvpoly_poly_coeff_le_lem_62
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (bs.model.ne _ mvpoly_poly_coeff_le_lem_62)
  obtain ⟨v, S, s1, s2⟩ := artin_galois_iff_lem_332 (e := deriv_eq_zero_lem D) b (h := algebraMap (PolynomialRingsNs402 D) B (.X 0) * aeval Θ (.X i₀ * ∏ i ∈ T, .X i)) (mul_ne_zero
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (MvPolynomial.X_ne_zero 0)) fun z => mul_ne_zero i0 t0 (by
      have := h_step_hyp_55546 (.X i₀ * ∏ i ∈ T, .X i) ⟨_, mvpoly_poly_coeff_le_lem_62⟩ 1
      rw [z, map_zero] at this
      simpa using this.symm))
  have key : ∀ a ∈ S, ∃ (x : D.X) (u : ℂ), v 0 ≠ 0 ∧ v = u • s x ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, a = u ^ k * CombinatoricsGraphNs1064.idealIdealDef D γ (w * k) f x := fun a m => by
    obtain ⟨ψ, n, rfl, c⟩ := s2 a m
    simp only [map_mul, map_prod, MvPolynomial.aeval_X, c, MvPolynomial.eval_X, mul_ne_zero_iff] at n
    obtain ⟨x, m, μ, -, e⟩ := bs.model.image (fun i => ψ (Θ i)) (fun z => n.2.1 (congrFun z i₀)) ⟨T, hT, n.2.2⟩ fun j P q z =>
      (abelian_heights_eq_of_mvpoly_poly_lem_10 ψ Θ P).symm.trans (by
        rw [e1 (aeval Θ P) 0 fun x t => by rw [h_step_hyp_55546, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q, z x x.2, mul_zero, map_zero], map_zero])
    have h_step_hyp_13224 : ∀ P, ψ (aeval Θ P) = eval (μ • θ x) P := fun P => (abelian_heights_eq_of_mvpoly_poly_lem_10 ψ Θ P).trans (congrArg (eval · P) e)
    have n0 := n.1
    have matrixLinearDef_166 : ∀ i, v 0 ^ k₀ * v i = μ ^ w * (s x 0 ^ k₀ * s x i) := fun i => by
      have := congrArg ψ (matrix_linear_ne_zero_lem_334 i)
      rw [c, h_step_hyp_13224, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (witt_subspace_eq_lem_336 i), ← core_arithmetic_exists_lem_182 i x m] at this
      simpa using this
    have core_arithmetic_ne_zero_lem_264 : μ ^ w ≠ 0 := left_ne_zero_of_mul ((matrixLinearDef_166 0).symm.trans_ne (mul_ne_zero (pow_ne_zero _ n0) n0))
    have := (Polynomial.hom_eval₂ p _ ψ.toRingHom _).symm.trans ((congrArg ψ core_arithmetic_ne_zero_lem_70).trans (map_zero ψ))
    rw [show ψ.toRingHom.comp (aeval Θ).toRingHom = eval (μ • θ x) from RingHom.ext h_step_hyp_13224, show ψ.toRingHom _ =
      μ ^ (w * k) * (ψ b * v 0 ^ (k₀ * k) / μ ^ (w * k)) from (map_mul ψ _ _).trans (by
        rw [map_pow, c, MvPolynomial.eval_X, mul_div_cancel₀ _ (pow_mul μ w k ▸ pow_ne_zero _ core_arithmetic_ne_zero_lem_264)]), p1, p2 ⟨x, m⟩,
      mul_comm p.natDegree, mul_assoc, pow_mul, mul_eq_zero_iff_left (pow_ne_zero _ core_arithmetic_ne_zero_lem_264), Finset.prod_eq_zero_iff] at this
    obtain ⟨_, q', z⟩ := this
    obtain ⟨β, q, rfl⟩ := Finset.mem_image.1 q'
    have j := (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (d2 β q)) m).1
    refine ⟨⟨x, m⟩, μ ^ w * s x 0 ^ k₀ / v 0 ^ k₀, n0, funext fun i => ?_, β, d2 β q, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← matrixLinearDef_166, mul_div_cancel_left₀ _ (pow_ne_zero _ n0)]
    · replace z : _ = f (arithmeticAction β x) * s (arithmeticAction β x) 0 ^ (k₀ * k) / D.detDef_26 (IsAbsPropPred2 D β) x ^ ((k₀ + 1) * (w * k)) := sub_eq_zero.1 z
      rw [show s (arithmeticAction β x) 0 = D.detDef_26 (IsAbsPropPred2 D β) x ^ w * s x 0 from (fs 0).2 β (d2 β q) x m,
        pow_mul μ, div_eq_iff (pow_ne_zero _ core_arithmetic_ne_zero_lem_264), ← eq_div_iff (pow_ne_zero _ n0)] at z
      change _ = _ * (f (arithmeticAction β x) / D.detDef_26 (IsAbsPropPred2 D β) x ^ (w * k))
      rw [z, div_pow]
      field_simp
      ring
  haveI : Nonempty D.X := ⟨⟨_, mvpoly_poly_coeff_le_lem_62⟩⟩
  choose! x u v0 core_arithmetic_eq_lem_15176 γ g1 g2 using key
  have sum_mem_lem_736 : ∀ y y', abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y'} = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y} → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y := fun y y' q =>
    let ⟨γ, i, _, r, q⟩ := q.le (WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ rfl); ⟨γ, i, r ▸ q⟩
  obtain ⟨T', t1, t2, matrix_linear_le_lem_2088⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun a => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {(x a).1}) (S : Set ℂ)
    (S.image fun a => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {(x a).1}) (by simp [Set.SurjOn])
  rw [← s1]
  refine (Finset.card_le_mul_card_image (f := fun a => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {(x a).1}) S Y (Finset.forall_mem_image.2 fun a₀ m₀ =>
    (Finset.card_le_card (t := Δ.image fun β => u a₀ ^ k * CombinatoricsGraphNs1064.idealIdealDef D β (w * k) f (x a₀)) fun a₁ q => ?_).trans
      (Finset.card_image_le.trans (d1.trans l.2.2)))).trans (Nat.mul_le_mul_left _ (matrix_linear_le_lem_2088 ▸ Finset.card_image_le.trans
        (fb v T' x u fun a m => ⟨fun z => v0 a (t1 m) (by rw [core_arithmetic_eq_lem_15176 a (t1 m), z, zero_smul]; rfl), core_arithmetic_eq_lem_15176 a (t1 m), fun b m' β i q =>
          t2 m' m (Set.ext fun y => ⟨?_, ?_⟩)⟩)))
  · obtain ⟨m₁, q⟩ := Finset.mem_filter.1 q
    obtain ⟨β, i, e⟩ := sum_mem_lem_736 _ _ q
    obtain ⟨β', q', r⟩ := d3 _ (mul_mem (g1 a₁ m₁) i)
    have j := (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) (x a₀).2).1
    have h1 : v 0 = u a₀ * s (x a₀) 0 := congrFun (core_arithmetic_eq_lem_15176 a₀ m₀) 0
    have h2 : v 0 = u a₁ * s (x a₁) 0 := congrFun (core_arithmetic_eq_lem_15176 a₁ m₁) 0
    rw [e, show s (arithmeticAction β (x a₀)) 0 = D.detDef_26 (IsAbsPropPred2 D β) (x a₀) ^ w * s (x a₀) 0 from (fs 0).2 β i _ (x a₀).2, ← mul_assoc] at h2
    refine Finset.mem_image.2 ⟨β', q', Eq.trans ?_ (g2 a₁ m₁).symm⟩
    rw [← matrix_linear_eq_lem_336 cn l.1 a (d2 _ q') r (x a₀).2, ← MatrixLinearNs826.K.core_arithmetic_eq_lem_1752 cn _ i (x a₀).2, CombinatoricsGraphNs1064.idealIdealDef, ← e,
      mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm.trans_ne (v0 a₀ m₀))) (h1.symm.trans h2)]
    field_simp
    ring
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' i, _, rfl, by rw [q, core_arithmetic_eq_lem_24950]⟩
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' (inv_mem i), _, rfl, by rw [q, ← core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩
end

theorem dim (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (bp : IsTensorLiouvilleExistsPred30) (fs : MatrixLinearNs1676.IsMatrixNormExistsPred) (matrix_linear_eq_lem_534 : IsMvpolyPolyAbsExistsPred4)
    (d0 : IsLinIndepExistsPred12) (h0 : E.CardStruct) : IsCardExistsPred108 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := matrix_linear_eq_lem_534 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : PolynomialRingsNs1260 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := by pb
  refine ⟨e, fun D ι X Γ Y k j f sum_eq_lem_636 hn complexAnalyticDef_134 l a li => ?_⟩
  obtain ⟨w, r, polynomial_rings_lt_lem_158, abelianHeightsDef_260, z, f₁, b₁⟩ := H₁ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_lt_of_norm_lem lv fs three_pos dvd_rfl polynomial_rings_lt_lem_158 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, matrix_linear_eq_lem_9940⟩ := MatrixLinearStruct126 core_arithmetic_le_lem_6338 polynomial_rings_lt_lem_158 (fun i => (s1 i).1) s2
  replace matrix_linear_eq_lem_9940 := fun k f (q : CoreArithmeticStepNs2 D Γ 1 k f) => matrix_linear_eq_lem_9940 k f (core_arithmetic_iff_lem_556.1 q).1 (witt_subspace_eq_lem_2272 Γ Y k _ l (submodule_deg_abs_le_lem q w))
  have dg := fun f => @nat_deg_le_of_card_lem D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 polynomial_rings_lt_lem_158 matrix_linear_eq_lem_9940 l lv cn matrix_linear_le_lem_368 poly_prop_of_coeff_lem_4 IsMatrixSumEqPred2 s1 (convex_measure_eq_lem_120 e1 e2 polynomial_rings_lt_lem_158 matrix_linear_eq_lem_9940 l (c := c₂) (fun y m =>
    (H₂ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 3 w s three_pos dvd_rfl polynomial_rings_lt_lem_158 s1 (fun k f => witt_subspace_eq_lem_3180 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((CoreArithmeticNs3660 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => combinatorics_graph_eq_zero_of_poly_lin_indep_lem s1 (fun k j f => H₃ D ι X k j f sum_eq_lem_636 hn complexAnalyticDef_134) rfl)
  have en : deriv_eq_zero_lem D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | ideal_zmod_eventually_lem
  · exact Nat.zero_le _
  have a' : ∀ i, CoreArithmeticStepNs2 D Γ 1 (w * k) fun x => f i x * f ⟨0, ideal_zmod_eventually_lem⟩ x ^ (w - 1) := fun i => by
    rw [polynomial_rings_le_lem_1506 polynomial_rings_lt_lem_158]; exact artin_galois_mem_lem_518 (a i) (submodule_deg_abs_le_lem (a _) _)
  choose b hb using fun i => matrix_linear_eq_lem_9940 _ _ (a' i)
  have artin_galois_le_lem_2990 : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, ideal_zmod_eventually_lem⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (finrank_le_lem_280 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 _ (core_arithmetic_iff_lem_556.1 (sum_mem_lem_1572 a u)).1 _ (core_arithmetic_iff_lem_556.1 (submodule_deg_abs_le_lem (a ⟨0, ideal_zmod_eventually_lem⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (artin_galois_le_lem_2990 u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, ideal_zmod_eventually_lem⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sum_mem_lem_1572 a' u) (artin_galois_le_lem_2990 u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (abelianHeightsDef_260.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := witt_subspace_eq_lem_2272 Γ Y k _ l (sum_mem_lem_1572 a' u)
  have := e1 _ 0 fun x t => (sum_exists_of_mvpoly_poly_lem_4 (f := fun x => ∑ i, u i * (f i x * f ⟨0, ideal_zmod_eventually_lem⟩ x ^ (w - 1))) e2 (artin_galois_le_lem_2990 u) P x t).trans
    ((matrix_eq_lem_1402 (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (core_arithmetic_ne_zero_lem_70 x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩

end PureShimura.CoreArithmeticNs3740.J
