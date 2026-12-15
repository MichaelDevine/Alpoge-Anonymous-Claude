import Proofs.CoreArithmetic.CoreArithmeticNs2394CoreArithmeticNs1426
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def polyDef_92 (D : Module.End ℝ (PlacedSiteTensor g ℝ)) : Module.End ℝ (PlacedSiteTensor g ℝ) := (-(1 / 64) : ℝ) • ((D * D + (20 : ℝ) • 1) * D ^ 2)

open Polynomial in
theorem matrix_linear_eq_lem_2358 (D : Module.End ℝ (PlacedSiteTensor g ℝ)) (h : D * (D ^ 2 + 4) * (D ^ 2 + 16) = 0) :
    polyDef_92 D * polyDef_92 D = polyDef_92 D ∧ D * polyDef_92 D = D := by
  have ev : ∀ p q : ℝ[X], (∀ z : ℝ, p.eval z = q.eval z) → aeval D p = aeval D q :=
    fun p q h => by rw [Polynomial.funext h]
  have e0 : polyDef_92 D = aeval D (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)) := by
    simp only [polyDef_92, aeval_mul, aeval_add, aeval_X_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have e1 : aeval D (X * (X ^ 2 + 4) * (X ^ 2 + 16) : ℝ[X]) = 0 := by
    simpa only [aeval_mul, aeval_add, aeval_X_pow, aeval_X, map_ofNat] using h
  have e2 := ev (X * (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)))
    (X + C (-(1 / 64) : ℝ) * (X * (X ^ 2 + 4) * (X ^ 2 + 16))) fun z => by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]; ring
  rw [aeval_mul, ← e0, aeval_add, aeval_mul, e1, mul_zero, add_zero, aeval_X] at e2
  refine ⟨?_, e2⟩
  conv_lhs => lhs; rw [polyDef_92]
  rw [smul_mul_assoc, pow_two, mul_assoc, mul_assoc, e2, ← pow_two]
  rfl

theorem matrix_linear_eq_lem_13254 (D : Module.End ℝ (PlacedSiteTensor g ℝ)) (y : PlacedSiteTensor g ℝ) :
    polyDef_92 D y = (-(1 / 64) : ℝ) • (D (D (D (D y))) + (20 : ℝ) • D (D y)) := by
  simp only [polyDef_92, pow_two, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

theorem cont_eq_lem_88 {y : AbelianHeightsNs14 g ℝ → PlacedSiteTensor g ℝ} (h : Continuous y) : Continuous fun a => complexAnalyticDef_62 a a (y a) := by
  have h1 : Continuous fun a : AbelianHeightsNs14 g ℝ => complexAnalyticDef_68 a := (matrixDef_478 ℝ (g := g)).continuous_of_finiteDimensional
  exact (h1.matrix_mul h).sub (h.matrix_mul h1)

theorem matrix_linear_eq_of_cont_lem_2 (y : PlacedSiteTensor g ℝ) : Continuous fun a : AbelianHeightsNs14 g ℝ => polyDef_92 (complexAnalyticDef_62 a a) y := by
  simp only [matrix_linear_eq_lem_13254]
  have h2 := cont_eq_lem_88 (cont_eq_lem_88 (continuous_const (y := y)))
  exact ((cont_eq_lem_88 (cont_eq_lem_88 h2)).add (h2.const_smul (20 : ℝ))).const_smul (-(1 / 64) : ℝ)

theorem matrix_linear_eq_zero_of_submodule_abs_lem {n : ℕ} (x : Fin n → PlacedSiteTensor g ℝ) (π : Module.End ℝ (PlacedSiteTensor g ℝ)) (hπ : π * π = π)
    (hst : ∀ i, π (x i) ∈ Submodule.span ℝ (Set.range x)) (K ε : ℝ)
    (hK : ∀ (t : Fin n → ℝ) (μ : ℝ), AbelianHeightsNs314 μ (∑ i, t i • x i) → ∀ i, |t i| ≤ K * μ) (hε : n * (K * ε) < 1)
    (h : ∀ i, AbelianHeightsNs314 ε (π (x i))) (i : Fin n) : π (x i) = 0 := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst i)
  have h1 : ∀ i j, |t i j| ≤ K * ε := fun i => hK _ _ (by rw [ht]; exact h i)
  ext p q
  have h2 : ∀ i, |π (x i) p q| ≤ K * ε * ∑ j, |π (x j) p q| := by
    intro i
    have e : π (x i) = ∑ j, t i j • π (x j) := by
      conv_lhs => rw [← hπ, Module.End.mul_apply, ← ht i, map_sum]
      simp only [map_smul]
    rw [e, Matrix.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ j, |π (x j) p q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : ∑ j, |π (x j) p q| = 0 := le_antisymm (by nlinarith) h4
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h5 i (Finset.mem_univ _))

def prodDef_68 : PlacedSiteTensor g ℝ →ₗ[ℝ] (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g) → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_linear_prop_of_lin_indep_abs_lem_2 {n : ℕ} {B K : ℝ}
    (hg : ∀ x : Fin n → (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g) → ℤ, (∀ i a, |(x i a : ℝ)| ≤ B) →
      LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
        ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ K * μ)
    (x : Fin n → PlacedSiteTensor g ℤ) (hx : ∀ i, AbelianHeightsNs314 B (x i)) (hli : LinearIndependent ℝ fun i => submoduleDef_244 (x i))
    (t : Fin n → ℝ) (μ : ℝ) (h : AbelianHeightsNs314 μ (∑ i, t i • submoduleDef_244 (x i))) : ∀ i, |t i| ≤ K * μ := by
  refine hg (fun i a => x i a.1 a.2) (fun i a => ?_)
    (hli.map' prodDef_68 (LinearMap.ker_eq_bot'.2 fun z hz => by ext p q; exact congrFun hz (p, q))) t μ fun a => ?_
  · have h1 := hx i a.1 a.2
    rwa [Int.norm_eq_abs] at h1
  · have h1 := h a.1 a.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, submoduleDef_244, Matrix.map_apply, Real.norm_eq_abs] using h1

theorem matrix_linear_prop_of_card_lem_20 (γ : IsMultiplicativeSpectrumPoint g) (a : AbelianHeightsNs14 g ℝ) (v : PlacedSiteTensor g ℤ) {B E η m : ℝ} (hm : m = Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g))
    (hB : 2 ≤ B) (ha : AbelianHeightsNs314 B a) (mvpoly_poly_eq_lem_1986 : AbelianHeightsNs314 E (complexAnalyticDef_70 γ)) (polynomial_rings_eq_lem_4406 : AbelianHeightsNs314 E (complexAnalyticDef_70 γ⁻¹))
    (h1 : AbelianHeightsNs314 η ((complexAnalyticDef_62 (complexAnalyticDef_136 ℝ γ⁻¹ a) (complexAnalyticDef_136 ℝ γ⁻¹ a) ^ 2) (submoduleDef_244 v))) :
    AbelianHeightsNs314 ((16 * m ^ 2 + 20) * B ^ 2 * (m * (m * (E * η) * E))) (polyDef_92 (complexAnalyticDef_62 a a) (submoduleDef_244 (complexAnalyticDef_70 γ * v * complexAnalyticDef_70 γ⁻¹))) := by
  have h2 : submoduleDef_244 (complexAnalyticDef_70 γ) * (complexAnalyticDef_62 (complexAnalyticDef_136 ℝ γ⁻¹ a) (complexAnalyticDef_136 ℝ γ⁻¹ a) ^ 2) (submoduleDef_244 v) * submoduleDef_244 (complexAnalyticDef_70 γ⁻¹) =
      (complexAnalyticDef_62 a a ^ 2) (submoduleDef_244 (complexAnalyticDef_70 γ * v * complexAnalyticDef_70 γ⁻¹)) := by
    rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ← core_arithmetic_eq_lem_4906, ← core_arithmetic_eq_lem_4906, core_arithmetic_eq_lem_15126, ← matrix_eq_lem_284,
      ← matrix_eq_lem_284]
  have c1 : AbelianHeightsNs314 E (submoduleDef_244 (complexAnalyticDef_70 γ)) := matrix_iff_lem_2.2 mvpoly_poly_eq_lem_1986
  have c2 : AbelianHeightsNs314 E (submoduleDef_244 (complexAnalyticDef_70 γ⁻¹)) := matrix_iff_lem_2.2 polynomial_rings_eq_lem_4406
  have h3 := norm_le_lem_362 (norm_le_lem_362 c1 h1) c2
  have matrix_linear_le_lem_2040 := card_eq_lem_638 ha
  rw [← hm] at h3 matrix_linear_le_lem_2040
  rw [h2] at h3
  have polynomial_rings_le_lem_1078 := (((matrix_linear_le_lem_2040.mul matrix_linear_le_lem_2040).add (card_eq_lem_120.smul (20 : ℝ))).smul (-(1 / 64) : ℝ)).mono
    (K' := (16 * m ^ 2 + 20) * B ^ 2) (by
      rw [norm_neg, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (m * B)])
  rw [polyDef_92, ← smul_mul_assoc, Module.End.mul_apply]
  exact polynomial_rings_le_lem_1078 _ _ h3

theorem matrix_linear_eq_zero_of_cont_lem {X : Type} [TopologicalSpace X] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {n : ℕ}
    (u : X → Fin n → PlacedSiteTensor g ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) 𝒯) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t ∈ 𝒯, (∀ i, AbelianHeightsNs314 ε (u t i)) → ∀ i, u t i = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ∀ i, u t₀ i = 0) :
    ∀ t ∈ 𝒯, ∀ i, u t i = 0 := by
  let f : X → ℝ := fun t => ∑ a : Fin n × (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g), ‖u t a.1 a.2.1 a.2.2‖
  have hfc : ContinuousOn f 𝒯 := continuousOn_finset_sum _ fun a _ =>
    ((continuous_id.matrix_elem a.2.1 a.2.2).norm).comp_continuousOn (hu a.1)
  have hf1 : ∀ t ∈ 𝒯, f t ≤ ε → ∀ i, u t i = 0 := fun t ht h => hz t ht fun i p q =>
    le_trans (Finset.single_le_sum (f := fun a : Fin n × (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g) => ‖u t a.1 a.2.1 a.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, p, q))) h
  have hf2 : ∀ t, (∀ i, u t i = 0) → f t = 0 :=
    fun t h => Finset.sum_eq_zero fun a _ => by rw [h, Matrix.zero_apply, norm_zero]
  intro t ht
  refine hf1 t ht ?_
  by_contra h
  obtain ⟨s, hs, h2⟩ := hc.intermediate_value h₀ ht hfc
    (show ε ∈ Set.Icc (f t₀) (f t) from ⟨by rw [hf2 t₀ h0]; exact hε.le, (not_le.1 h).le⟩)
  rw [hf2 s (hf1 s hs h2.le)] at h2
  exact hε.ne h2

open Pointwise in
theorem matrix_linear_eq_lem_4414 : IsPolynomialRingsEqPred280 := by
  intro l1 sqrtNormIntegralDef gram _ artin_galois_le_of_submodule_sum_lem cont_abs_mem_lem_2 g
  obtain ⟨c₁, hs⟩ := artin_galois_le_of_submodule_sum_lem g
  obtain ⟨c₂, hg⟩ := gram ((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := core_arithmetic_le_lem_288 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ?_⟩
  intro G _ ρ 𝒯 A B η v F hA hB h_eq_hyp_9522 core_arithmetic_eq_lem_15176 τ hτ matrix_eq_zero_lem_168 h0 hη hw
  obtain ⟨supp_coeff_le_of_mvpoly_poly_lem_80, n, w, hn, h_deriv_hyp_20, hli, mvpoly_poly_submodule_exists_lem_6⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB core_arithmetic_eq_lem_15176 fun a ha => by
    have h := h_eq_hyp_9522 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → PlacedSiteTensor g ℤ := fun γ => complexAnalyticDef_70 (ρ false γ) * v * complexAnalyticDef_70 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, core_arithmetic_eq_lem_13604, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, complexAnalyticDef_70 (ρ false γ) * z * complexAnalyticDef_70 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, core_arithmetic_eq_lem_994, mul_assoc]⟩
  have hW : submoduleDef_294 (Set.range y) = Submodule.span ℝ (Set.range fun i => submoduleDef_244 (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := mvpoly_poly_submodule_exists_lem_6 γ (hA' γ)
      rwa [submoduleDef_294, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (complexAnalyticDef_62 (artinGaloisDef_132 (τ false)) (artinGaloisDef_132 (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (submoduleDef_294 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((cont_abs_mem_lem_2 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (submoduleDef_294 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [core_arithmetic_eq_zero_lem_842, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have val_fld_2436 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_step_hyp_13734 := matrix_linear_prop_of_lin_indep_abs_lem_2 ((hg _ val_fld_2436).1 n) (fun i => y (w i)) (fun i => artin_galois_le_lem_50 (supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_step_hyp_13734
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => matrix_linear_eq_lem_2358 _ (core_arithmetic_eq_zero_lem_922 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, AbelianHeightsNs314 ε (polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 (y (w i))))) →
      ∀ i, polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 (y (w i))) = 0 := by
    intro τ' hτ'
    refine matrix_linear_eq_zero_of_submodule_abs_lem _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_step_hyp_13734 ?_
    · rw [← hW, matrix_linear_eq_lem_13254]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have h_le_hyp_8702 := hz τ hτ fun i p q => by
    obtain ⟨L, val_fld_5668, hL2, val_fld_4420⟩ := h_deriv_hyp_20 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact val_fld_5668.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← val_fld_4420, List.prod_inv_reverse]⟩
    rw [map_inv, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (F.mem τ hτ false)).2] at h1
    have h_lt_hyp_1032 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)
    refine le_trans (matrix_linear_prop_of_card_lem_20 _ _ v hm hB matrix_eq_zero_lem_168 (artin_galois_le_lem_50 mvpoly_poly_eq_lem_1986 hBe) (artin_galois_le_lem_50 polynomial_rings_eq_lem_4406 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) h_lt_hyp_1032).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → ArtinGaloisNs1088 g => artinGaloisDef_132 (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have core_arithmetic_eq_lem_7230 := matrix_linear_eq_zero_of_cont_lem F.conn (fun τ' i => polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 (y (w i))))
    (fun i => (matrix_linear_eq_of_cont_lem_2 (submoduleDef_244 (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ h_le_hyp_8702
  intro τ' hτ'
  have h2 : polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 v) = 0 := by
    have h3 : submoduleDef_244 v ∈ submoduleDef_294 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (core_arithmetic_eq_lem_7230 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]

end MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
