import Proofs.CoreArithmetic.ConvexMeasureNs670MatrixLinearNs74

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs670
open Matrix Complex Metric Filter Topology
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem ConvexMeasureGenNs SchemesCurvesNs450 ArtinGaloisNs2082 MvpolyPolyAbsStruct20 IsArtinGaloisEqPred1606)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 IsCardProdExistsPred12 ArtinGaloisNs3102 ArtinGaloisStruct496 IsPolynomialRingsIffPred CoreArithmeticNs938 IsPolynomialRingsNeZeroPred40 CoreArithmeticNs1770 FinrankMeasurableSubmoduleStruct CoreArithmeticNs2252)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280}

theorem matrix_eq_lem_760 {S : Set ℂ} {m w : ℂ} {δ : ℝ} (hn : S.Nonempty) (hm : m ≠ 0) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b * m - w‖ ≤ δ) :
    ‖IsCoreArithmeticExistsPred526 S * m - w‖ ≤ 2 * δ := by
  have e : ∀ b, ‖b - w / m‖ * ‖m‖ = ‖b * m - w‖ := fun b => by rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hm]
  have := norm_le_lem_140 (w := w / m) (δ := δ / ‖m‖) hn fun b hb =>
    ⟨(h b hb).1, (le_div_iff₀ (norm_pos_iff.2 hm)).2 (e b ▸ (h b hb).2)⟩
  rwa [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.2 hm), e] at this

section
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : IsMultiplicativeSpectrumPoint G X e d}
  {j : G → X → ℂ} {w : X → ℝ} (J : S.MatrixLinearNs44 j w)
include J
theorem IsMultiplicativeSpectrumPoint.MatrixLinearNs44.mvpoly_poly_eq_lem (x : X) : j 1 x = 1 := mul_left_cancel₀ (J.matrix_linear_ne_zero_of_matrix_lem_2 1 x) (by simpa using (J.mul 1 1 x).symm)
theorem IsMultiplicativeSpectrumPoint.MatrixLinearNs44.core_arithmetic_eq_lem_90 (g : G) (x : X) : j g⁻¹ (g • x) = (j g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← J.mul, inv_mul_cancel, J.mvpoly_poly_eq_lem])
theorem IsMultiplicativeSpectrumPoint.MatrixLinearNs44.norm_integral_eq_of_measurable_lem (g : G) (v : ℂ) (k : ℕ) : ‖v‖ * √(w (g • S.y) ^ k) = ‖v / j g S.y ^ k‖ := by
  have a : w S.y = 1 := le_antisymm (J.polynomial_rings_lt_lem_158 _).2.1 (by simpa [S.primeDef] using (J.polynomial_rings_lt_lem_158 S.y).2.2)
  rw [eq_inv_of_mul_eq_one_left ((J.norm_sum_eq_lem_28 g S.y).trans a), inv_pow, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), norm_div, norm_pow, div_eq_mul_inv]
end

theorem val_exists_lem {gp : IsPolynomialRingsIffPred} {e : ℕ} {d : Fin 2 → ℕ} {S : IsMultiplicativeSpectrumPoint (MatrixLinearNs74 gp D) D.X e d} (hy : S.y = sumDef_200 D) (hq : ∀ x z, S.q x z = √(derivDef_10 D x z))
    (J : S.MatrixLinearNs44 (fun g x => IsCardProdExistsPred12 D g x) fun x => matrixMatrixDef_4 D x) {ι : Type} (l : ι → CoreArithmeticNs1920 D.n ℝ) (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (k : ℕ) (r : ℝ)
    (B : ℂ) : ∃ Φ : CoreArithmeticNs2252 D.n → ℂ, Measurable Φ ∧ (∀ g, ‖Φ g‖ ≤ 1) ∧ ∀ g : MatrixLinearNs74 gp D, Φ g.1 = IsCoreArithmeticExistsPred526 {b | ∃ (a : ι) (x : D.X),
      (g • x).1 ∈ SchemesCurvesNs450 D (l a) ∧ S.q S.y x < r ∧ f a (g • x).1 / IsCardProdExistsPred12 D g x ^ k / B = b} := by
  let integralDef_36 : CoreArithmeticNs2252 D.n → Set ℂ := fun g => {b | ∃ p : {p : ι × D.X // p.2.1 ∈ SchemesCurvesNs450 D (l p.1)},
    g ∈ {g : CoreArithmeticNs2252 D.n | √(derivDef_10 D D.y₀ (of g *ᵥ p.1.2.1)) < r} ∧ f p.1.1 p.1.2 * IsCardProdExistsPred12 D (of g) p.1.2 ^ k / B = b}
  have co : Continuous (of : CoreArithmeticNs2252 D.n → CoreArithmeticNs1920 D.n ℝ) := continuous_id
  refine ⟨fun g => IsCoreArithmeticExistsPred526 (integralDef_36 fun i j => (of g)⁻¹ i j), (measurable_abs_exists_of_cont_lem_2 (fun p => by
      have := (co.matrix_mulVec (continuous_const (y := p.1.2.1))).sub (continuous_const (y := D.y₀))
      exact isOpen_lt (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt continuous_const) fun p =>
      (continuous_const.mul (((((continuous_const.matrix_mul (co.matrix_map continuous_ofReal)).matrix_mul
        continuous_const).matrix_mul continuous_const).add continuous_const).matrix_det.pow k)).div_const B).comp cont_measurable_matrix_eq_lem,
    fun _ => norm_le_lem_954 _, fun g => ?_⟩
  have matrix_linear_eq_lem_2184 : (fun i j => (of g.1)⁻¹ i j : CoreArithmeticNs2252 D.n) = (g⁻¹).1 := rfl
  refine (congrArg (fun m => IsCoreArithmeticExistsPred526 (integralDef_36 m)) matrix_linear_eq_lem_2184).trans (congrArg IsCoreArithmeticExistsPred526 (Set.ext fun b => ?_))
  have e1 : ∀ x : D.X, √(derivDef_10 D D.y₀ (of (g⁻¹).1 *ᵥ (g • x).1)) = S.q S.y x := fun x => by
    rw [hq, hy]; exact congrArg (fun z : D.X => √(derivDef_10 D D.y₀ z)) (inv_smul_smul g x)
  have e2 : ∀ a (x : D.X), f a (g • x).1 * IsCardProdExistsPred12 D (of (g⁻¹).1) (g • x).1 ^ k = f a (g • x).1 / IsCardProdExistsPred12 D g x ^ k := fun a x => by
    rw [div_eq_mul_inv, ← inv_pow]; exact congrArg (_ * · ^ k) (J.core_arithmetic_eq_lem_90 g x)
  refine ⟨fun ⟨⟨⟨a, x⟩, hx⟩, p, q⟩ => ?_, fun ⟨a, x, hx, p, q⟩ =>
    ⟨⟨(a, g • x), hx⟩, (e1 x).trans_lt p, (congrArg (· / B) (e2 a x)).trans q⟩⟩
  obtain ⟨x, rfl⟩ : ∃ z, x = g • z := ⟨g⁻¹ • x, by simp⟩
  exact ⟨a, x, hx, (e1 x).symm.trans_lt p, (congrArg (· / B) (e2 a x)).symm.trans q⟩

theorem matrix_linear_eq_lem_192 (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (nu : CoreArithmeticNs938) (cl : IsPolynomialRingsNeZeroPred40) (ap : CoreArithmeticNs1770) (pr : FinrankMeasurableSubmoduleStruct) : IsArtinGaloisEqPred1606 :=
    fun D t η h1 h2 hη => by
  obtain ⟨e, d, S, μ, hy, hq, hN, hΛ, hA, hl, J, -⟩ :=
    coreArithmeticDef_62 tr combinatoricsGraphDef_234 gp nu cl (t := t) ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, (sumDef_200 D).2⟩, h2⟩
  replace J := J cn
  obtain ⟨C, hC⟩ := pr D
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have SchemesCurvesNs650 : 2 ≤ ‖B‖ := by linarith [Real.one_le_exp S.coeff_eq_lem_2.le]
  have constantZero : 0 < ‖B‖ := by linarith
  have WittSubspaceNs1172 := norm_pos_iff.1 constantZero
  obtain ⟨R, c₁, hR⟩ := hC (1 / 8 / ‖B‖) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := J.fin ap hη (R := |R| + 1) (by positivity) (ε := 1 / 12) (by norm_num)
  obtain ⟨c₂, h₂⟩ := mvpoly_poly_abs_eq_lem_12 hδ
  refine ⟨max (max c₁ c₂) ⌈C * ‖B‖⌉₊, fun k hk Γ Ω ι _ s l K f W hΓ _ hγ hf hK => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨τ, t0, hτ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h₂ k hk.1.2
  rw [linear_recurrence_eq_lem_500] at W
  have polynomialRingsDef_766 : ∀ g : MatrixLinearNs74 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have H := hτ k linear_recurrence_eq_lem_486 {x | x.1 ∈ Ω} ι s (fun a => {x | x.1 ∈ SchemesCurvesNs450 D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) (fun a x => f a x)
    ⟨fun a g hg x => (abs_exists_lem g hg x).trans (hΛ _ _).symm,
      fun a x hx => let ⟨h, m, e, c⟩ := W.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((polynomialRingsDef_766 _).trans e), c⟩,
      fun h hh i => by
        obtain ⟨a, rfl, u, m, n, c⟩ := W.den h.1 h.2 (polynomialRingsDef_766 h ▸ hh) i
        exact ⟨a, rfl, ⟨u, m⟩, (hN _ _).2 n, c⟩,
      fun h hh a b polynomialRingsDef_692 artin_galois_le_lem_2234 u hu v core_arithmetic_eq_lem_15176 fa fb x hx q => by
        rw [hq, polynomialRingsDef_766] at q
        obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := W.core_arithmetic_eq_lem_11764 h.1 h.2 (polynomialRingsDef_766 h ▸ hh) a b polynomialRingsDef_692 artin_galois_le_lem_2234 ⟨u, u.2, (hN _ _).1 hu, by rw [← polynomialRingsDef_692]; exact fa⟩
          ⟨v, v.2, (hN _ _).1 core_arithmetic_eq_lem_15176, by rw [← artin_galois_le_lem_2234]; exact fb⟩ x.1 hx ⟨x.2, (Real.sqrt_le_iff.1 q).2⟩
        exact ⟨⟨z, matrix_linear_ne_zero_lem_38⟩, W.sub a b matrix_linear_mem_lem_1776, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, matrix_linear_mem_lem_616⟩, hK a b z matrix_linear_mem_lem_1776⟩,
      fun a => hl _ (hf a).1⟩ fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((hf a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.polynomial_rings_lt_lem_158 x).1.le k)] at this
  obtain ⟨Φ, m1, log_sum_prod_exists_lem, core_arithmetic_eq_lem_9548⟩ := val_exists_lem hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, h_step_hyp_11454⟩, core_arithmetic_eq_lem_20322⟩ := hR k hk.1.1 Φ m1 log_sum_prod_exists_lem
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (h_step_hyp_11454 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m h_step_hyp_61992 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    have := mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_20322 g.1 g.2).1 constantZero.le
    rw [← polynomialRingsDef_766, e] at this
    refine le_trans (le_of_eq ?_) (this.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    simp only [norm_integral_eq_of_measurable_lem, norm_mul]; ring
  · let γ' : MatrixLinearNs74 gp D := ⟨γ.1, (hΓ γ n).1⟩
    have key : ∀ a (g : MatrixLinearNs74 gp D) (x : D.X), (((γ' * g) • x).1 ∈ SchemesCurvesNs450 D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ SchemesCurvesNs450 D (l a)) ∧
        ((g • x).1 ∈ SchemesCurvesNs450 D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / IsCardProdExistsPred12 D (γ' * g).1 x ^ k =
          f a (g • x).1 / IsCardProdExistsPred12 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := hγ ⟨γ, n⟩ a
      rw [mul_smul, show IsCardProdExistsPred12 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨abs_exists_lem γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.matrix_linear_ne_zero_of_matrix_lem_2 γ' (g • x))))⟩
    have := (core_arithmetic_eq_lem_20322 γ.1 γ'.2).2.1 (fun g coreArithmeticDef_2634 => (core_arithmetic_eq_lem_9548 (γ' * ⟨g, coreArithmeticDef_2634⟩)).trans ((core_arithmetic_eq_lem_9548 ⟨g, coreArithmeticDef_2634⟩).trans (congrArg IsCoreArithmeticExistsPred526 ?_)).symm) y m
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    obtain ⟨φ, p1, p2⟩ := H g fun x hx => h_step_hyp_61992 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
    have lt : ∀ x : D.X, k * derivDef_10 D D.y₀ x < R → S.q S.y x < (|R| + 1) * τ := fun x h => by
      rw [hq, hy]
      refine (Real.sqrt_lt' (by positivity)).2 (show derivDef_10 D D.y₀ x < _ from ?_)
      have a1 := mul_lt_mul_of_pos_right h (pow_pos t0 2)
      rw [mul_right_comm, linear_recurrence_eq_lem_486, one_mul] at a1
      rw [mul_pow]
      exact a1.trans_le (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self R, abs_nonneg R]) (sq_nonneg τ))
    have mvpoly_poly_eq_lem_1986 := (core_arithmetic_eq_lem_20322 g.1 g.2).2.2 (fun x => φ (μ (D.co D.y₀ x)) / B) (2 * (1 / 12 / ‖B‖)) ⟨fun ξ => φ (μ ξ) * B⁻¹,
      (p1.comp μ.differentiableOn (by
        rintro _ ⟨x, ⟨a1, a2⟩, rfl⟩; exact ⟨⟨x, a1⟩, lt _ a2, hA _⟩)).mul_const _, fun _ _ => div_eq_mul_inv _ _⟩ fun g' m' h' => by
      obtain ⟨⟨a, x, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩ := p2 ⟨g', m'⟩ (lt _ (by rwa [polynomialRingsDef_766]))
      rw [show Φ (g.1 * g' : CoreArithmeticNs1920 D.n ℝ) = _ from core_arithmetic_eq_lem_9548 (g * ⟨g', m'⟩)]
      refine matrix_eq_lem_760 ⟨_, a, x, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩ (pow_ne_zero k (J.matrix_linear_ne_zero_of_matrix_lem_2 ⟨g', m'⟩ (sumDef_200 D))) ?_
      rintro _ ⟨a, x, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩
      obtain ⟨core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := matrix_linear_ne_zero_lem_334 a x witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
      rw [hA, polynomialRingsDef_766, hy] at polynomial_rings_eq_lem_2634
      refine ⟨by rw [norm_div, div_le_iff₀ constantZero]; linarith, ?_⟩
      rw [div_mul_eq_mul_div, ← sub_div, norm_div]
      exact div_le_div_of_nonneg_right polynomial_rings_eq_lem_2634 constantZero.le
    have polynomial_rings_eq_lem_4406 := ((p2 1 (by rw [one_smul, S.primeDef]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.primeDef]; positivity)).2
    have polynomial_rings_eq_lem_3516 := (J.norm_integral_eq_of_measurable_lem g (f a (g • S.y).1) k).symm.trans_le ((hf a).2 _ m)
    refine (J.norm_integral_eq_of_measurable_lem g _ k).trans_le ?_
    rw [show IsCardProdExistsPred12 D (1 : MatrixLinearNs74 gp D).1 S.y = 1 from J.mvpoly_poly_eq_lem _, one_pow, mul_one, mul_one, one_smul, hA] at polynomial_rings_eq_lem_4406
    rw [← polynomialRingsDef_766, show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at mvpoly_poly_eq_lem_1986
    rw [show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at polynomial_rings_eq_lem_4406
    simp only [Pi.sub_apply]
    generalize φ _ = P, IsCardProdExistsPred12 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at *
    have polynomial_rings_exists_lem_690 : ‖P / B‖ ≤ 1 := by
      rw [norm_div, div_le_one constantZero]
      linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
    have core_arithmetic_le_lem_4402 : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := mvpoly_poly_eq_lem_1986.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl polynomial_rings_exists_lem_690) (by positivity))).trans (le_of_eq (by ring)))
    rw [le_div_iff₀ constantZero, ← norm_mul, sub_mul, div_mul_cancel₀ _ WittSubspaceNs1172, div_mul_eq_mul_div] at core_arithmetic_le_lem_4402
    rw [sub_div]
    linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
end PureShimura.ConvexMeasureNs670
