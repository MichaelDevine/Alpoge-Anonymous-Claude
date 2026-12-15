module
public import Proofs.ComplexAnalytic.CorollariesComplexAnalytic92Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart7
import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEqPart2
import Proofs.MatrixLinear.CorollariesCoreArithmeticLe
import Proofs.MatrixLinear.CorollariesAbsLe2442Part2
import Proofs.MatrixLinear.CorollariesDiscrEq40
import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart5
import Proofs.CoreArithmetic.CoreArithmeticNs1176TendstoNorm2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : matrixZmodDef_32 p}

private theorem discr_det_card_eq_zero_lem (ht : t ≠ 0) {N : ℕ} (hN : p ∣ N) {σ : ℍ} (hσ : 1 / 3 < σ.im) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_32 p => ψ.det = t),
      (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N else 0) *
        (discrDef_8 1 ψ σ / ModularForm.discriminant σ) ^ N =
      (p : ℂ) ^ (12 * N * (Finset.univ.filter fun ψ : matrixZmodDef_32 p => ψ.det = t ∧ ψ 1 0 = 0).card) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hg := ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ.filter fun ψ : matrixZmodDef_32 p => ψ.det = t) fun ψ _ =>
    (ConvexMeasureAlgebraNs.const (pow_ne_zero (if ψ 1 0 = 0 then 12 * N else 0) hp)).mul (discr_eq_lem_16 1 ψ hN)
  refine (hg.complex_analytic_eq_lem_574 (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ).trans ?_
  · have hb := det_eq_of_bij_lem (t := t) (U := g.1.map (↑))
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2 det_one
    refine (Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_).symm
    have h := congrArg (· ^ N) (discr_zmod_eq_zero_of_det_lem ((Finset.mem_filter.1 hψ).2 ▸ ht) g τ)
    simp only [mul_div_assoc, mul_pow, ← pow_mul, ite_mul, zero_mul] at h
    rw [Matrix.mul_one, h]
  · simp only [mul_one, Finset.prod_pow_eq_pow_sum, ← Finset.sum_filter, Finset.filter_filter,
      Finset.sum_const, smul_eq_mul, mul_comm (12 * N)]

private theorem sum_prod_mem_lem_172 {ι : Type*} (s : Finset ι) (f : ι → ℤ) {x : ℂ} (hx : x ≠ 0) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private theorem core_arithmetic_eq_lem_202 {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (h : ∀ᶠ τ in atImInfty, f τ = g τ) (τ : ℍ) : f τ = g τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 h
  obtain ⟨σ, hσ⟩ := (show ∀ᶠ z in atImInfty, Y < z.im from
    tendsto_comap.eventually (eventually_gt_atTop Y)).exists
  refine sub_eq_zero.1 (congrFun (eq_zero_of_frequently (τ := σ) (hf.sub hg)
    (Eventually.frequently ?_)) τ)
  filter_upwards [nhdsWithin_le_nhds
    ((isOpen_lt continuous_const continuous_im).mem_nhds hσ)] with z hz
  exact sub_eq_zero.2 (hY z (le_of_lt hz))

private theorem prod_mem_lem_144 {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, MDiff (f i)) :
    MDiff fun τ => ∏ i ∈ s, f i τ :=
  Finset.prod_fn s f ▸ MDifferentiable.prod h

private theorem discr_exists_lem_6 : MDiff discrMatrixDef :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

private theorem det_norm_eventually_lem (a : ℂ) : ∀ᶠ τ in atImInfty, discrMatrixDef τ ≠ a :=
  (CoreArithmeticNs1176.tendsto_norm_prop_lem_2.eventually_ne_atTop ‖a‖).mono
    fun _ h h' => h (congrArg norm h')

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p}
  {m : matrixZmodDef_32 p → Fin r → Fin r → matrixZmodPrimeDef p} {R : matrixZmodDef_32 p → ℍ → ℍ → ℂ}

private theorem core_arithmetic_prop_of_det_lem_6 (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem prod_eq_lem_236 (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_32 p => ψ.det = t), R ψ τ σ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : matrixZmodDef_32 p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ IsCoreArithmeticLtPred88 k,
          (discrMatrixDef τ - discrMatrixDef (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * detSumZmodDef c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hN := H.det_le_lem_4.1
  obtain ⟨Y₁, h_eq_hyp_166⟩ := det_eq_lem_228 H
  obtain ⟨Y₂, h_eq_hyp_428⟩ := complex_analytic_lt_lem_40 (p := p) matrix_eq_zero_lem_168
  choose! u hu using h_eq_hyp_428
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have h_step_hyp_41162 : 1 / 3 < σ.im := by linarith
  have h_lt_hyp_2044 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set O := Finset.univ.filter fun ψ : matrixZmodDef_32 p => ψ.det = t
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * detSumZmodDef c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then IsDetSumZmodLtPred t c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ IsCoreArithmeticLtPred88 k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [IsCoreArithmeticLtPred88, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(complex_analytic_eq_lem_30 _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(complex_analytic_eq_lem_30 _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem (s := O) fun ψ hψ =>
    (((((complex_analytic_eq_lem_1022 (-sumZmodDef 0 c ψ m₀)).mul (ConvexMeasureAlgebraNs.const (zpow_ne_zero
      (-sumZmodDef 1 c ψ m₀) (qParam_ne_zero (h := p) σ)))).mul (h_eq_hyp_166 σ
      (by linarith [le_abs_self Y₁]) ψ (Finset.mem_filter.1 hψ).2)).pow 24).mul
      (discr_eq_lem_16 0 ψ hN)).mul (ConvexMeasureAlgebraNs.const (mul_ne_zero (pow_ne_zero
      (if ψ 1 0 = 0 then 12 * N₀ else 0) hp) ((discr_eq_lem_16 1 ψ hN).ne_zero σ h_step_hyp_41162)))).mul
    ((ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.Icc 1 m₀) fun k hk => ConvexMeasureAlgebraNs.sum_prod_mem_of_mvpoly_poly_lem (s := IsCoreArithmeticLtPred88 k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ h_lt_hyp_2044).1.pow E))
  obtain ⟨g, h_step_hyp_50890, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ ConvexMeasureAlgebraNs p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ IsCoreArithmeticLtPred88 k,
    (discrMatrixDef τ - discrMatrixDef (ρ x)) ^ e x with hM
  have h_log_hyp_324 : MDiff M := prod_mem_lem_144 fun _ _ => prod_mem_lem_144 fun _ _ =>
    (discr_exists_lem_6.sub mdifferentiable_const).pow _
  have h_step_hyp_33862 : MDiff fun τ => ∏ ψ ∈ O, R ψ τ σ :=
    prod_mem_lem_144 fun ψ hψ => (core_arithmetic_prop_of_det_lem_6 h (Finset.mem_filter.1 hψ).2 σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → discrMatrixDef τ ≠ discrMatrixDef σ → ∏ ψ ∈ O, R ψ τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ ∈ O, prodZmodDef c ψ m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ IsCoreArithmeticLtPred88 k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (discrMatrixDef τ - discrMatrixDef σ)) ^ E := by
      rw [← (hu σ h_lt_hyp_2044).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (det_prod_zmod_mem_lem H _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ ∈ O, (discrMatrixDef τ - discrMatrixDef σ) ^ sumDef_356 c ψ m₀ = (discrMatrixDef τ - discrMatrixDef σ) ^ E := by
      rw [sum_prod_mem_lem_172 _ _ hj', det_sum_mem_lem_2 H, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [h_step_hyp_50890]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC ψ (Finset.mem_filter.1 hψ).2 τ σ
      ((hB ⟨ψ, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, discrDef_4, combinatoricsGraphDef_172,
      mul_div_mul_comm]
    ring
  have prop_fld_1538 : ∀ᶠ τ in atImInfty, M τ * (discrMatrixDef τ - discrMatrixDef σ) ≠ 0 := by
    filter_upwards [det_norm_eventually_lem (discrMatrixDef σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (IsCoreArithmeticLtPred88 k)).2 fun x _ =>
        det_norm_eventually_lem (discrMatrixDef (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have h_ideal_mem_hyp_64 := fun τ => hg.complex_analytic_eq_lem_574 (τ := τ)
    (N := fun τ => (∏ ψ ∈ O, R ψ τ σ) * (discrMatrixDef τ - discrMatrixDef σ)) (M := fun τ => M τ * (discrMatrixDef τ - discrMatrixDef σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, core_arithmetic_mem_lem_484])
    (h_log_hyp_324.mul (discr_exists_lem_6.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using prop_fld_1538.exists) fun τ hτ => ?_
  · refine core_arithmetic_eq_lem_202 h_step_hyp_33862 (mdifferentiable_const.mul h_log_hyp_324) ?_
    filter_upwards [det_norm_eventually_lem (discrMatrixDef σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, h_ideal_mem_hyp_64 τ h₂, ← discr_det_card_eq_zero_lem ht hN h_step_hyp_41162]
    congr 1
    have h1 := det_prod_zmod_mem_lem H 0 σ
    have h2 : ∀ ψ : matrixZmodDef_32 p, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ injDegDef c ψ a b d =
          qParam p σ ^ sumZmodDef 1 c ψ m₀ := fun ψ => by
      simp only [sumZmodDef, ← sum_prod_mem_lem_172 _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (sumZmodDef 1 c ψ m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · have hb := det_eq_of_bij_lem (t := t) (V := γ.1.map (↑)) det_one
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).2
    rw [core_arithmetic_mem_lem_484, Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_]
    rw [Matrix.one_mul]
    exact (h.convex_measure_eq_of_cont_lem_46 ψ γ 1 τ σ (Finset.mem_filter.1 hψ).2).2
  · by_cases hj : discrMatrixDef τ = discrMatrixDef σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem ComplexAnalyticNs148.prod_eq (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10) (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_32 p => ψ.det = t), R ψ τ₁ τ₂ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : matrixZmodDef_32 p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ IsCoreArithmeticLtPred88 k,
          (discrMatrixDef τ₁ - discrMatrixDef (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * detSumZmodDef c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine core_arithmetic_eq_lem_202 (prod_mem_lem_144 fun ψ hψ =>
    (core_arithmetic_prop_of_det_lem_6 h (Finset.mem_filter.1 hψ).2 τ₁).2) (mdifferentiable_const.mul
      (prod_mem_lem_144 fun k hk => prod_mem_lem_144 fun x hx => ?_))
    ((prod_eq_lem_236 matrix_eq_zero_lem_168 H ht h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [IsCoreArithmeticLtPred88, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (discr_exists_lem_6.comp (complex_analytic_eq_lem_826 _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

end Corollaries
