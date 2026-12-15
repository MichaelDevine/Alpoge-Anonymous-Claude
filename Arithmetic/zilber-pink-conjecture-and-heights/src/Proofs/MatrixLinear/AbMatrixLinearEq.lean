import Proofs.CoreArithmetic.GWittSubspaceNs304
import Proofs.MatrixLinear.AbCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.Ab
open PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc CoreArithmeticNs1070 absDef)
variable {s : Sc} {D : PolynomialRingsNs280} {c c₁ c₂ i j : ℕ}
open Matrix Complex PureShimura.L PureShimura.PolynomialRingsNs280 Filter
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 matrix_linear_prop_lem_28 convexMeasureDef_696 core_arithmetic_eq_zero_lem_696 matrix_linear_eq_of_matrix_lem_1010 matrix_eq_lem_502 core_arithmetic_eq_zero_lem_236 core_arithmetic_eq_lem_3660 matrix_eq_lem_2502)
open PureShimura.N.CoreArithmeticNs2508 (complexAnalyticDef_2 polynomial_rings_prop_lem_12)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 matrix_iff_lem_2 core_arithmetic_iff_of_matrix_lem_22 core_arithmetic_le_lem_288)
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ} (z : Z s D)
include z
theorem matrix_linear_eq_lem_9000 {ξ : X → IsPolynomialRingsEqPred490 D.n ℂ} (h : CoreArithmeticNs2626 s w 1 3 fun x => ad D.L ℂ (ξ x)) :
    (CoreArithmeticNs2626 s w 1 6 fun x => D.e2 (ξ x)) ∧ CoreArithmeticNs2626 s w 1 8 fun x => complexAnalyticDef_2 (D.e2 (ξ x)) :=
  have := z.polynomial_rings_eq_lem_2
  have : CoreArithmeticNs2626 s w 1 6 fun x => D.e2 (ξ x) := by
    simp only [PolynomialRingsNs280.e2, pow_two]
    exact (CoreArithmeticNs2626.mvpoly_poly_eq_lem.add h).add ((h.core_arithmetic_mem_lem_6 h).smul (2 : ℂ)⁻¹)
  ⟨this, ((CoreArithmeticNs2626.const z.IsNormNormLePred.2).core_arithmetic_mem_lem_6 this.mvpoly_poly_eq_lem_4).core_arithmetic_mem_lem_6 (.const z.IsNormNormLePred.1)⟩
theorem matrix_linear_eq_of_norm_lem_20 {y : X → IsPolynomialRingsEqPred490 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) :
    (CoreArithmeticNs2626 s w 1 6 fun x => D.pm (y x)) ∧ CoreArithmeticNs2626 s w 1 6 fun x => D.mvpoly_poly_coeff_ne_zero_lem (y x) := by
  have := z.polynomial_rings_eq_lem_2
  have e : ∀ y : IsPolynomialRingsEqPred490 D.n ℝ, ‖mvpoly_poly_eq_lem_10 y‖ ≤ ‖y‖ := fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (norm_real _).trans_le (norm_le_pi_norm _ i)
  have h : CoreArithmeticNs2626 s w 1 3 fun x => D.artinGaloisDef_152 (y x) := .matrix_linear_eventually_lem_2 z fun x B _ p => (h x B p).imp (e _).trans (e _).trans
  have a := ((h.smul I).core_arithmetic_prop_lem_12 (h.core_arithmetic_mem_lem_6 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.core_arithmetic_mem_lem_6 h)).smul (2 : ℂ)⁻¹).mvpoly_poly_eq_lem_14
  simp only [← pow_two] at a c
  exact ⟨a, c⟩
theorem matrix_linear_eq_of_norm_lem_6 {y : X → IsPolynomialRingsEqPred490 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) {v : X → CoreArithmeticNs1920 D.n ℂ} (k : CoreArithmeticNs2626 s w m i v) (b : Bool) :
    CoreArithmeticNs2626 s w m (i + 9) fun x => core_arithmetic_eq_lem_17920 (y x) (v x) b := by
  have := z.polynomial_rings_eq_lem_2
  obtain ⟨a, c⟩ := matrix_linear_eq_of_norm_lem_20 z h
  cases b
  exacts [((a.core_arithmetic_mem_lem_6 k).r (CoreArithmeticNs2626.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 a)).up _, (((CoreArithmeticNs2626.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 c).core_arithmetic_mem_lem_6 k).r c).up _]
end
theorem matrix_linear_eq_lem_4142 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (submoduleDef_176 : Z s D) : coreArithmeticDef_1576 D (s.convex_measure_le_lem_54 25) := by
  have := submoduleDef_176.polynomial_rings_eq_lem_2
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := matrix_linear_eq_lem_9000 submoduleDef_176 (CoreArithmeticNs2626.matrix_linear_eventually_lem_2 submoduleDef_176 (w := fun (p : IsPolynomialRingsEqPred490 D.n ℝ × CoreArithmeticNs1920 D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ AbelianHeightsNs314 p.2.2 p.2.1)
    fun p B b h => .inl (submoduleDef_176.co _ h.1))
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_9000 submoduleDef_176 (CoreArithmeticNs2626.matrix_linear_eventually_lem_2 submoduleDef_176 (w := fun (p : IsPolynomialRingsEqPred490 D.n ℝ × (Bool → CoreArithmeticNs1920 D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, AbelianHeightsNs314 p.2.2 (p.2.1 b)) fun p B b h => .inl (submoduleDef_176.co _ h.1))
  have polynomial_rings_eq_lem_3516 := matrix_linear_eq_of_norm_lem_6 submoduleDef_176 (y := Prod.fst) (fun p B h => .inr h.2.1) ((mvpoly_poly_eq_lem_1986.core_arithmetic_mem_lem_6 ((CoreArithmeticNs2626.wt fun _ _ h => h.2.2 false).add
    ((CoreArithmeticNs2626.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (matrix_linear_eq_of_norm_lem_20 submoduleDef_176 (y := fun _ => D.y₀) fun _ _ _ => .inl submoduleDef_176.sumDef_200).1).core_arithmetic_mem_lem_6 (.wt fun _ _ h => h.2.2 true)))).r polynomial_rings_eq_lem_4406)
  have linear_recurrence_eq_lem_486 := fun b => (matrix_linear_eq_of_norm_lem_6 submoduleDef_176 (y := fun _ => D.y₀) (fun _ _ _ => .inl submoduleDef_176.sumDef_200)
    ((a2.core_arithmetic_mem_lem_6 (.wt fun _ _ h => core_arithmetic_iff_of_matrix_lem_22.2 h.2)).r a1) b).up 25
  have linear_recurrence_eq_lem_500 := (((polynomial_rings_eq_lem_3516 false).add (polynomial_rings_eq_lem_3516 true)).smul 2).up 25
  unfold CoreArithmeticNs2626 PureShimuraBounds.H.MatrixLinearNs1840 at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  beta_reduce at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  intro z
  have g : PolynomialRingsRingNs (N.PolynomialRingsNs328.polynomialRingsDef_854 _) fun ξ => D.e2 ξ := MatrixLinearNs2564.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((PolynomialRingsRingNs.const (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹).mul g.mvpoly_poly_eq_lem_4).mul (PolynomialRingsRingNs.const (matrix_linear_mem_lem_2370 D.L ℂ))).mul (PolynomialRingsRingNs.const (z.map ofReal))).mul g
  have p : ∀ b, PolynomialRingsRingNs (N.PolynomialRingsNs328.polynomialRingsDef_854 _) fun ξ => core_arithmetic_eq_lem_17920 D.y₀ (complexAnalyticDef_2 (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((PolynomialRingsRingNs.const _).mul v).mul (PolynomialRingsRingNs.const _)) (((PolynomialRingsRingNs.const _).mul v).mul (PolynomialRingsRingNs.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ sumDef_200).2 y h
  have u := (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ sumDef_200).2.1 _ t1)
  have abs_ne_zero_lem_140 := (((artinGaloisDef_260 D).2.2 _ sumDef_200).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (polynomial_rings_prop_lem_12 u)] at abs_ne_zero_lem_140
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((abs_ne_zero_lem_140 _).1 (matrix_linear_eq_lem_11874 h e)).1 ((abs_ne_zero_lem_140 _).1 (matrix_linear_eq_lem_11874 h e)).2),
    fun B μ b => ⟨fun q l => matrixLinearDef_184 q (linear_recurrence_eq_lem_486 l (y, z, μ) B b ⟨h, q⟩), fun q r => matrix_linear_prop_lem_1580 ?_⟩⟩
  have := matrixLinearDef_184 (r false) (linear_recurrence_eq_lem_500 (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← polynomial_rings_prop_lem_2038 ((abs_ne_zero_lem_140 (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (complexAnalyticDef_2 _), mul_eq_one_comm.1 (polynomial_rings_prop_lem_12 u), one_mul, mul_one]
  exact matrix_linear_eq_lem_10014 sumDef_200 _
open Pointwise in
theorem matrix_linear_eq_lem_5166 (lv : F.CanonicalHeights) [CoreArithmeticNs1070 s D.n 0] [CoreArithmeticNs1070 s c₁ 9] [CoreArithmeticNs1070 s c₂ 9] (hs : coreArithmeticDef_2042 D c₁) (hg : coreArithmeticDef_2256 D.n c₂) : WittSubspaceNs304 s 25 (coreArithmeticDef_1652 D) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  have : CoreArithmeticNs1070 s e 12 := ⟨he ▸ absDef s _ _⟩
  obtain ⟨c₃, _, h₃⟩ := suppCoeffSumDef_2 s (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ⟨absDef s _ _⟩, fun G _ ρ 𝒯 A B F hA hB η v sh core_arithmetic_eq_lem_15176 τ hτ _ h0 hη hw => ?_⟩
  have h_step_hyp_1910 : PolynomialRingsNs1658 (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨supp_coeff_le_of_mvpoly_poly_lem_80, n, w, hn, h_deriv_hyp_20, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB core_arithmetic_eq_lem_15176 h_step_hyp_1910 h_step_hyp_1910
  have st : MatrixLinearNs92 (ρ false) (ρ false) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A⁻¹ v) := fun γ => matrix_linear_mem_lem_1312 (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := matrix_linear_eq_of_mvpoly_poly_lem h_deriv_hyp_20 sp
  have s0 : Stab (complexAnalyticDef_62 (τ false) (τ false)) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A⁻¹ v) := matrix_linear_mem_of_submodule_lem_68 _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact cont_abs_mem_lem_2 lv F st hτ matrix_linear_le_lem_1484 (by rw [h0]; exact zero_mem _) γ)
  have WittSubspaceNs1172 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ WittSubspaceNs1172 (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ matrix_linear_exists_lem_1464 hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (artin_galois_le_lem_50 (supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)).1 hBe a.1 a.2))
    (li.map' (prodDef_68 _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have matrix_deriv_coeff_eq_lem : Continuous fun t : Bool → IsPolynomialRingsEqPred490 D.n ℝ => ad D.L ℝ (t false) :=
    (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := matrix_linear_eq_zero_of_cont_norm_lem F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => complexAnalyticDef_62 (t false) (t false)
      (submoduleDef_244 ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((matrix_deriv_coeff_eq_lem.matrix_mul continuous_const).sub (continuous_const.matrix_mul matrix_deriv_coeff_eq_lem)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (submodule_eq_lem_40 _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (submodule_mem_lem_328 (sub ⟨i, rfl⟩))) (s0 _ (submodule_mem_lem_328 (sub ⟨i, rfl⟩)))))
      simp only [core_arithmetic_eq_zero_lem_842] at hs
      refine funext fun p => congrFun₂ (small li (matrix_linear_eq_lem_10634 ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le WittSubspaceNs1172) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := h_deriv_hyp_20 i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact sqrtNormIntegralDef b hb, by rw [← core_arithmetic_le_lem_1308, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)).2 _ rfl
      have := norm_le_lem_362 (norm_le_lem_362 (matrix_iff_lem_2.2 (artin_galois_le_lem_50 mvpoly_poly_eq_lem_1986 hBe)) h1) (matrix_iff_lem_2.2 (artin_galois_le_lem_50 polynomial_rings_eq_lem_4406 hBe)) p q
      refine ((congrArg (fun A : CoreArithmeticNs1920 D.n ℝ => ‖A p q‖) (core_arithmetic_eq_lem_4906 lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ WittSubspaceNs1172 (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => matrix_linear_mem_of_submodule_lem_68 _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (submodule_mem_lem_328 matrix_linear_le_lem_1484))
end PureShimura.MatrixLinearNs1216.Ab
