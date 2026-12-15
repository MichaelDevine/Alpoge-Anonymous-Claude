module
public import Proofs.MatrixLinear.MatrixLinearGradedNsGradedIdealPrimeIff

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs3564.MatrixLinearNs154
open MvPowerSeries IsLocalRing Finsupp MatrixLinearGradedNs

theorem complex_analytic_eq_lem_28 (Λ : PeriodPair) : (Λ.lattice : Set ℂ).Countable :=
  (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * Λ.ω₁ + p.2 * Λ.ω₂).mono fun y hy => by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hy
    exact ⟨(m, n), rfl⟩

theorem submodule_ne_of_finrank_sum_lem (Λ : PeriodPair) (s : Finset ℂ) : ∃ b, ∀ q ∈ s, b - q ∉ Λ.lattice := by
  by_contra h
  push Not at h
  have hc : (⋃ q ∈ (s : Set ℂ), (fun l => q + l) '' (Λ.lattice : Set ℂ)).Countable :=
    s.finite_toSet.countable.biUnion fun q _ => (complex_analytic_eq_lem_28 Λ).image _
  refine not_countable_complex (hc.mono fun b _ => ?_)
  obtain ⟨q, hq, hb⟩ := h b
  exact Set.mem_biUnion (Finset.mem_coe.2 hq) ⟨b - q, hb, add_sub_cancel q b⟩

theorem matrix_linear_exists_lem_1258 {Λ : PeriodPair} {a b : ℂ} (h : a - b ∉ Λ.lattice) : b - a ∉ Λ.lattice :=
  fun h' => h (by simpa using Λ.lattice.neg_mem h')

theorem mvpoly_poly_supp_mem_lem_110 (Λ : PeriodPair) (c : ℂ) (D : Finset ℂ) : ∃ b b' : ℂ, ∀ q ∈ D,
    q - b ∉ Λ.lattice ∧ q - b' ∉ Λ.lattice ∧ q - -(c + b + b') ∉ Λ.lattice := by
  classical
  obtain ⟨b, hb⟩ := submodule_ne_of_finrank_sum_lem Λ D
  obtain ⟨b', hb'⟩ := submodule_ne_of_finrank_sum_lem Λ (D ∪ D.image fun q => -(q + c + b))
  refine ⟨b, b', fun q hq => ⟨matrix_linear_exists_lem_1258 (hb q hq), matrix_linear_exists_lem_1258 (hb' q (Finset.mem_union_left _ hq)), ?_⟩⟩
  have := hb' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
  rwa [show b' - -(q + c + b) = q - -(c + b + b') by ring] at this

def IsProdIffPred (θ : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) : ℂ := ∏ j, θ (t - a j)

variable {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem matrix_linear_iff_lem_484 (hθ : CoreArithmeticNs218 Λ η θ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) :
    IsProdIffPred θ a t ≠ 0 ↔ ∀ j, t - a j ∉ Λ.lattice := by
  simp [IsProdIffPred, Finset.prod_ne_zero_iff, hθ.zero_iff]

theorem diff_prod_eq_lem_2 (hθ : CoreArithmeticNs218 Λ η θ) {n : ℕ} (a : Fin n → ℂ) : Differentiable ℂ (IsProdIffPred θ a) := by
  have : IsProdIffPred θ a = ∏ j, fun t => θ (t - a j) := by ext; simp [IsProdIffPred, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun j _ => hθ.differentiable.comp (differentiable_id.sub_const _)

theorem matrix_linear_prop_of_sum_lem_14 (hθ : CoreArithmeticNs218 Λ η θ) {n N : ℕ} (hn : n = 2 * N) (a : Fin n → ℂ) (ha : ∑ j, a j = 0) :
    AbelianHeightsNs520 Λ η N (IsProdIffPred θ a) := by
  refine ⟨diff_prod_eq_lem_2 hθ a, fun ω hω z => ?_⟩
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e : ∀ j, θ (z + ω - a j) = (s : ℤ) * Complex.exp (η ω * (z - a j + ω / 2)) * θ (z - a j) := fun j => by
    rw [show z + ω - a j = z - a j + ω by ring, hs]
  have det_eq_lem_132 : ((s : ℤ) : ℂ) ^ n = 1 := by
    rw [hn, pow_mul, ← Int.cast_pow, sq, ← Units.val_mul, Int.units_mul_self]; simp
  have hsum : ∑ j, η ω * (z - a j + ω / 2) = N * η ω * (2 * z + ω) := by
    rw [Finset.sum_congr rfl fun j _ => (by ring : η ω * (z - a j + ω / 2) = η ω * (z + ω / 2) - η ω * a j),
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ha, Finset.card_univ, Fintype.card_fin, hn]
    ring
  simp only [IsProdIffPred, e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, det_eq_lem_132, one_mul, hsum]

theorem matrix_linear_mem_lem_1520 : AbelianHeightsNs520 Λ η 0 fun _ => 1 := ⟨differentiable_const _, fun _ _ _ => by simp⟩

theorem artin_galois_iff_lem_2 {N : ℕ} {u v : ℂ → ℂ} (hu : AbelianHeightsNs520 Λ η N u) (core_arithmetic_eq_lem_15176 : AbelianHeightsNs520 Λ η N v) (i : Fin 2) :
    (fun z : Fin 2 → ℂ => u (z i) * v (z i.rev)) ∈ submoduleDef_2 Λ η N := by
  fin_cases i
  · exact Submodule.subset_span ⟨u, v, hu, core_arithmetic_eq_lem_15176, rfl⟩
  · exact Submodule.subset_span ⟨v, u, core_arithmetic_eq_lem_15176, hu, funext fun z => mul_comm _ _⟩

theorem matrix_linear_mem_of_diff_lem {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i : Fin 2) : (fun z : Fin 2 → ℂ => u (z i)) ∈ poly_nat_deg_le_of_diff_norm_lem :=
  fun z _ => AnalyticAt.comp (g := u) (f := fun z : Fin 2 → ℂ => z i) (hu.analyticAt (z i))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z)

theorem deriv_eq_of_diff_lem_100 {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i j : Fin 2) (z : Fin 2 → ℂ) :
    IsSchemesCurvesEqPred302 j (fun z => u (z i)) z = if i = j then deriv u (z i) else 0 := by
  have h : HasFDerivAt (fun z : Fin 2 → ℂ => u (z i)) (deriv u (z i) • ContinuousLinearMap.proj i) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := u) (f := fun z : Fin 2 → ℂ => z i) z (hu (z i)).hasDerivAt
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i z)
  rw [IsSchemesCurvesEqPred302, h.fderiv]
  simp [Pi.single_apply]

theorem coeff_eq_lem_424 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : constantCoeff (mvpoly_poly_ideal_eq_zero_lem_10 x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change mvpoly_poly_ideal_eq_zero_lem_10 x f 0 = f x
  simp [mvpoly_poly_ideal_eq_zero_lem_10]

theorem coeff_eq_lem_346 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) (j : Fin 2) :
    coeff (single j 1) (mvpoly_poly_ideal_eq_zero_lem_10 x f) = IsSchemesCurvesEqPred302 j f x := by
  change mvpoly_poly_ideal_eq_zero_lem_10 x f (single j 1) = _
  fin_cases j <;> simp [mvpoly_poly_ideal_eq_zero_lem_10]

theorem matrix_le_lem_232 (matrix_det_prod_ne_zero_lem : CoreArithmeticNs3690) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hg : g ∈ poly_nat_deg_le_of_diff_norm_lem) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (f * g) = mvpoly_poly_ideal_eq_zero_lem_10 x f * mvpoly_poly_ideal_eq_zero_lem_10 x g := by
  obtain ⟨ι, -, h⟩ := (matrix_det_prod_ne_zero_lem x).1
  simpa [h] using map_mul ι ⟨f, hf⟩ ⟨g, hg⟩

theorem convex_measure_eq_lem_414 (matrix_det_prod_ne_zero_lem : CoreArithmeticNs3690) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (hg : g ∈ poly_nat_deg_le_of_diff_norm_lem) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (f + g) = mvpoly_poly_ideal_eq_zero_lem_10 x f + mvpoly_poly_ideal_eq_zero_lem_10 x g := by
  obtain ⟨ι, -, h⟩ := (matrix_det_prod_ne_zero_lem x).1
  simpa [h] using map_add ι ⟨f, hf⟩ ⟨g, hg⟩

theorem matrix_linear_eq_lem_7268 (matrix_det_prod_ne_zero_lem : CoreArithmeticNs3690) (x : Fin 2 → ℂ) (c : ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (c • f) = c • mvpoly_poly_ideal_eq_zero_lem_10 x f := by
  obtain ⟨ι, -, h⟩ := (matrix_det_prod_ne_zero_lem x).1
  simpa [h] using map_smul ι c ⟨f, hf⟩

theorem complex_analytic_prop_of_mvpoly_poly_lem_28 (matrix_det_prod_ne_zero_lem : CoreArithmeticNs3690) (x : Fin 2 → ℂ) : mvpoly_poly_ideal_eq_zero_lem_10 x 0 = 0 := by
  obtain ⟨ι, -, h⟩ := (matrix_det_prod_ne_zero_lem x).1
  simpa [h] using map_zero ι

theorem matrix_linear_eq_lem_12152 (matrix_det_prod_ne_zero_lem : CoreArithmeticNs3690) (x : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ poly_nat_deg_le_of_diff_norm_lem) (n : ℕ) :
    mvpoly_poly_ideal_eq_zero_lem_10 x (f ^ n) = mvpoly_poly_ideal_eq_zero_lem_10 x f ^ n := by
  obtain ⟨ι, -, h⟩ := (matrix_det_prod_ne_zero_lem x).1
  simpa [h] using map_pow ι ⟨f, hf⟩ n

theorem ideal_mem_of_coeff_lem (ol : AbelianHeightsNs542) {F : CoreArithmeticHomNs2 ℂ} {i : Fin 2} {d : ℂ} (h₀ : constantCoeff F = 0)
    (h₁ : ∀ j, coeff (single j 1) F = if i = j then d else 0) : F - d • X i ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ 2 := by
  classical
  rw [ideal_iff_lem_58 ol]
  refine nat_le_order fun μ hμ => ?_
  rw [artin_galois_eq_lem_4052] at hμ
  simp only [map_sub, map_smul, coeff_X, smul_eq_mul]
  obtain h | h | h : (μ 0 = 0 ∧ μ 1 = 0) ∨ (μ 0 = 1 ∧ μ 1 = 0) ∨ (μ 0 = 0 ∧ μ 1 = 1) := by omega
  · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨h.1, h.2⟩)
    simp [coeff_zero_eq_constantCoeff_apply, h₀, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · obtain rfl : μ = single 0 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]
  · obtain rfl : μ = single 1 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]

theorem ideal_mem_lem_156 {F U : CoreArithmeticHomNs2 ℂ} {i : Fin 2} {d : ℂ} (h : F - d • X i ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ 2) : F * U - (d * constantCoeff U) • X i ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ 2 := by
  have hU : U - C (constantCoeff U) ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) := ideal_prime_iff_of_fin_place_lem.2 (by simp)
  have hX : d • (X i : CoreArithmeticHomNs2 ℂ) ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) :=
    Submodule.smul_of_tower_mem _ _ (ideal_prime_iff_of_fin_place_lem.2 (constantCoeff_X i))
  rw [show F * U - (d * constantCoeff U) • X i = (F - d • X i) * U + d • X i * (U - C (constantCoeff U)) by
    simp only [smul_eq_C_mul, map_mul]; ring]
  refine add_mem (Ideal.mul_mem_right _ _ h) ?_
  rw [sq]
  exact Ideal.mul_mem_mul hX hU

theorem deriv_ne_zero_lem_58 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : CoreArithmeticNs218 Λ η θ) {n : ℕ}
    (a : Fin (n + 1) → ℂ) (h : ∀ j : Fin n, a 0 - a j.succ ∉ Λ.lattice) : deriv (IsProdIffPred θ a) (a 0) ≠ 0 := by
  have e : IsProdIffPred θ a = (fun t => θ (t - a 0)) * IsProdIffPred θ (Fin.tail a) := by
    ext t; simp [IsProdIffPred, Fin.prod_univ_succ, Fin.tail]
  have h₁ : HasDerivAt (fun t => θ (t - a 0)) (deriv θ (a 0 - a 0)) (a 0) :=
    ((hθ.differentiable _).hasDerivAt).comp_sub_const _ _
  have h₂ := h₁.mul (diff_prod_eq_lem_2 hθ (Fin.tail a) (a 0)).hasDerivAt
  rw [e, h₂.deriv, sub_self, (hθ.zero_iff 0).2 (zero_mem _), zero_mul, add_zero]
  exact mul_ne_zero (hθ.simple 0 (zero_mem _)) ((matrix_linear_iff_lem_484 hθ _ _).2 h)


def submoduleDef_198 {Γ : Type} (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (x : Γ → Fin 2 → ℂ) (W : Γ → CoreArithmeticHomNs2 ℂ) (matrix_det_prod_ne_zero_lem : CoreArithmeticNs3690)
    (he : ∀ n, ∀ h ∈ submoduleDef_2 Λ η n, h ∈ poly_nat_deg_le_of_diff_norm_lem) (n : ℕ) : Submodule ℂ (Γ → CoreArithmeticHomNs2 ℂ) where
  carrier := {v | ∃ h ∈ submoduleDef_2 Λ η n, v = fun γ => mvpoly_poly_ideal_eq_zero_lem_10 (x γ) h * W γ ^ n}
  add_mem' := by
    rintro _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ + h₂, add_mem m₁ m₂, funext fun γ => by
      simp only [Pi.add_apply]; rw [convex_measure_eq_lem_414 matrix_det_prod_ne_zero_lem _ (he n _ m₁) (he n _ m₂)]; ring⟩
  zero_mem' := ⟨0, zero_mem _, funext fun γ => by simp [complex_analytic_prop_of_mvpoly_poly_lem_28 matrix_det_prod_ne_zero_lem]⟩
  smul_mem' := by
    rintro c _ ⟨h, m, rfl⟩
    exact ⟨c • h, Submodule.smul_mem _ c m, funext fun γ => by
      simp only [Pi.smul_apply]; rw [matrix_linear_eq_lem_7268 matrix_det_prod_ne_zero_lem _ c (he n _ m), smul_mul_assoc]⟩

end MatrixLinearNs154

open MatrixLinearNs154 MatrixLinearGradedNs MvPowerSeries IsLocalRing Finsupp in
theorem matrix_linear_mem_lem_1098 : MatrixLinearNs154 := by
  intro ol matrix_det_prod_ne_zero_lem sl Λ η θ hθ Γ _ x hx
  classical
  have he : ∀ n, ∀ h ∈ submoduleDef_2 Λ η n, h ∈ poly_nat_deg_le_of_diff_norm_lem := fun n h hh => ((sl Λ η θ hθ n).1 h hh).1
  have hmul : ∀ a b, ∀ f ∈ submoduleDef_2 Λ η a, ∀ g ∈ submoduleDef_2 Λ η b, f * g ∈ submoduleDef_2 Λ η (a + b) :=
    fun a b f hf g hg => (sl Λ η θ hθ a).2.1 b (Submodule.mul_mem_mul hf hg)
  obtain ⟨b₀, hb₀⟩ := submodule_ne_of_finrank_sum_lem Λ (Finset.univ.image (fun p : Γ × Fin 2 => x p.1 p.2) ∪
    Finset.univ.image fun p : Γ × Fin 2 => -x p.1 p.2)
  have hpos : ∀ γ i, x γ i - b₀ ∉ Λ.lattice := fun γ i => matrix_linear_exists_lem_1258
    (hb₀ _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩)))
  have hneg : ∀ γ i, x γ i - -b₀ ∉ Λ.lattice := fun γ i => by
    have := hb₀ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩))
    rwa [show b₀ - -x γ i = x γ i - -b₀ by ring] at this
  set φ := IsProdIffPred θ ![b₀, -b₀]
  set χ := IsProdIffPred θ ![b₀, -b₀, b₀, -b₀]
  have hφ : AbelianHeightsNs520 Λ η 1 φ := matrix_linear_prop_of_sum_lem_14 hθ rfl _ (by simp)
  have hχ : AbelianHeightsNs520 Λ η 2 χ := matrix_linear_prop_of_sum_lem_14 hθ rfl _ (by simp [Fin.sum_univ_four])
  have h_ne_zero_hyp_34 : ∀ γ i, φ (x γ i) ≠ 0 := fun γ i => (matrix_linear_iff_lem_484 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
  have h_le_hyp_8654 : ∀ γ i, χ (x γ i) ≠ 0 := fun γ i => (matrix_linear_iff_lem_484 hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
    · exact hpos γ i
    · exact hneg γ i
  set w : (Fin 2 → ℂ) → ℂ := fun z => φ (z 0) * φ (z 1)
  have hw : w ∈ submoduleDef_2 Λ η 1 := Submodule.subset_span ⟨φ, φ, hφ, hφ, rfl⟩
  have hw0 : ∀ γ, w (x γ) ≠ 0 := fun γ => mul_ne_zero (h_ne_zero_hyp_34 γ 0) (h_ne_zero_hyp_34 γ 1)
  have h_mem_hyp_2700 : ∀ n, w ^ n ∈ submoduleDef_2 Λ η n := fun n => by
    induction n with
    | zero => exact pow_zero w ▸ Submodule.subset_span ⟨_, _, matrix_linear_mem_lem_1520, matrix_linear_mem_lem_1520, (mul_one 1).symm⟩
    | succ n ih => rw [pow_succ]; exact hmul n 1 _ ih _ hw
  set W : Γ → CoreArithmeticHomNs2 ℂ := fun γ => (mvpoly_poly_ideal_eq_zero_lem_10 (x γ) w)⁻¹
  have hW : ∀ γ, mvpoly_poly_ideal_eq_zero_lem_10 (x γ) w * W γ = 1 := fun γ =>
    MvPowerSeries.mul_inv_cancel _ (by rw [coeff_eq_lem_424]; exact hw0 γ)
  have h_prod_ne_zero_hyp_6 : ∀ γ, constantCoeff (W γ) ≠ 0 := fun γ h0 => by
    have := congrArg constantCoeff (hW γ)
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  refine ⟨fun N => ⟨w ^ N, h_mem_hyp_2700 N, fun γ => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hw0 γ)⟩, fun M => ?_⟩
  set V := submoduleDef_198 Λ η x W matrix_det_prod_ne_zero_lem he
  have one : ∀ n, (1 : Γ → CoreArithmeticHomNs2 ℂ) ∈ V n := fun n => ⟨w ^ n, h_mem_hyp_2700 n, funext fun γ => by
    rw [Pi.one_apply, matrix_linear_eq_lem_12152 matrix_det_prod_ne_zero_lem _ (he 1 w hw), ← mul_pow, hW, one_pow]⟩
  have mul : ∀ {a b : ℕ} {u v : Γ → CoreArithmeticHomNs2 ℂ}, u ∈ V a → v ∈ V b → u * v ∈ V (a + b) := by
    rintro a b _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ * h₂, hmul a b _ m₁ _ m₂, funext fun γ => by
      simp only [Pi.mul_apply]; rw [matrix_le_lem_232 matrix_det_prod_ne_zero_lem _ (he a _ m₁) (he b _ m₂), pow_add]; ring⟩
  have hψ : ∀ c (D : Finset ℂ), ∃ ψ : ℂ → ℂ, AbelianHeightsNs520 Λ η 2 ψ ∧ ψ c = 0 ∧ deriv ψ c ≠ 0 ∧
      ∀ d ∈ D, d - c ∉ Λ.lattice → ψ d ≠ 0 := fun c D => by
    obtain ⟨b, b', h_ne_zero_hyp_1932⟩ := mvpoly_poly_supp_mem_lem_110 Λ c (insert c D)
    refine ⟨IsProdIffPred θ ![c, b, b', -(c + b + b')], matrix_linear_prop_of_sum_lem_14 hθ rfl _ (by simp [Fin.sum_univ_four]),
      ?_, ?_, fun d hd hdc => (matrix_linear_iff_lem_484 hθ _ _).2 fun j => ?_⟩
    · by_contra coeff_ne_zero_of_val_lem
      exact (matrix_linear_iff_lem_484 hθ _ _).1 coeff_ne_zero_of_val_lem 0 (by simp)
    · have hc := h_ne_zero_hyp_1932 c (Finset.mem_insert_self c D)
      simpa using deriv_ne_zero_lem_58 hθ ![c, b, b', -(c + b + b')] fun j => by
        fin_cases j
        · simpa using hc.1
        · simpa using hc.2.1
        · simpa using hc.2.2
    · have hd' := h_ne_zero_hyp_1932 d (Finset.mem_insert_of_mem hd)
      fin_cases j
      · simpa using hdc
      · simpa using hd'.1
      · simpa using hd'.2.1
      · simpa using hd'.2.2
  have sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ v ∈ V n, constantCoeff (v γ') = 0 ∧ constantCoeff (v γ) ≠ 0 := by
    intro γ γ' coeff_ne_zero_of_val_lem
    obtain ⟨i, hi⟩ : ∃ i, x γ i - x γ' i ∉ Λ.lattice := by
      by_contra hcon
      push Not at hcon
      exact coeff_ne_zero_of_val_lem (hx γ γ' hcon).symm
    obtain ⟨ψ, hψs, h_step_hyp_23174, -, h_diff_on_diff_hyp_28⟩ := hψ (x γ' i) {x γ i}
    refine ⟨2, _, ⟨_, artin_galois_iff_lem_2 hψs hχ i, rfl⟩, ?_, ?_⟩
    · simp [coeff_eq_lem_424, h_step_hyp_23174]
    · simp only [map_mul, map_pow, coeff_eq_lem_424]
      exact mul_ne_zero (mul_ne_zero (h_diff_on_diff_hyp_28 _ (Finset.mem_singleton_self _) hi) (h_le_hyp_8654 γ i.rev)) (pow_ne_zero 2 (h_prod_ne_zero_hyp_6 γ))
  have gen : ∀ γ i, ∃ n, ∃ v ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ v γ ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) ∧
      v γ - d • X i ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ 2 := by
    intro γ i
    obtain ⟨ψ, hψs, h_step_hyp_23174, hψ', -⟩ := hψ (x γ i) ∅
    set F := mvpoly_poly_ideal_eq_zero_lem_10 (x γ) fun z => ψ (z i)
    set G := mvpoly_poly_ideal_eq_zero_lem_10 (x γ) fun z => χ (z i.rev)
    have h_eq_hyp_5496 : mvpoly_poly_ideal_eq_zero_lem_10 (x γ) (fun z => ψ (z i) * χ (z i.rev)) = F * G :=
      matrix_le_lem_232 matrix_det_prod_ne_zero_lem _ (matrix_linear_mem_of_diff_lem hψs.1 i) (matrix_linear_mem_of_diff_lem hχ.1 i.rev)
    have hF0 : constantCoeff F = 0 := by rw [coeff_eq_lem_424]; exact h_step_hyp_23174
    have h_mem_hyp_3392 : F - deriv ψ (x γ i) • X i ∈ maximalIdeal (CoreArithmeticHomNs2 ℂ) ^ 2 :=
      ideal_mem_of_coeff_lem ol hF0 fun j => by rw [coeff_eq_lem_346, deriv_eq_of_diff_lem_100 hψs.1]
    refine ⟨2, _, ⟨_, artin_galois_iff_lem_2 hψs hχ i, rfl⟩, deriv ψ (x γ i) * constantCoeff (G * W γ ^ 2),
      mul_ne_zero hψ' ?_, ?_, ?_⟩
    · simp only [G, map_mul, map_pow, coeff_eq_lem_424]
      exact mul_ne_zero (h_le_hyp_8654 γ i.rev) (pow_ne_zero 2 (h_prod_ne_zero_hyp_6 γ))
    · rw [h_eq_hyp_5496, mul_assoc]
      exact Ideal.mul_mem_right _ _ (ideal_prime_iff_of_fin_place_lem.2 hF0)
    · rw [h_eq_hyp_5496, mul_assoc]
      exact ideal_mem_lem_156 h_mem_hyp_3392
  obtain ⟨L, hL⟩ := schemes_curves_exists_of_scheme_lem_6 V one mul ol sep gen M
  refine ⟨L, fun y => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, core_arithmetic_eq_lem_15176⟩ := hL fun γ => y γ * W γ ^ L
  refine ⟨h, hh, fun γ => (ideal_iff_lem_58 ol).1 ?_⟩
  have hp : (mvpoly_poly_ideal_eq_zero_lem_10 (x γ) w * W γ) ^ L = 1 := by rw [hW γ, one_pow]
  rw [show mvpoly_poly_ideal_eq_zero_lem_10 (x γ) h - y γ = (mvpoly_poly_ideal_eq_zero_lem_10 (x γ) h * W γ ^ L - y γ * W γ ^ L) * mvpoly_poly_ideal_eq_zero_lem_10 (x γ) w ^ L by
    linear_combination (-(mvpoly_poly_ideal_eq_zero_lem_10 (x γ) h - y γ)) * hp]
  exact Ideal.mul_mem_right _ _ (core_arithmetic_eq_lem_15176 γ)

end Corollaries.CoreArithmeticNs3564
