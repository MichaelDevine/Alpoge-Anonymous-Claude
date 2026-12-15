import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

variable {X X' : Type} {n : ℕ}

private lemma fin_place_log_sum_exists_lem_2 (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass_2 g ≤ U.mass_2 g' := by
  unfold MatrixLinearNs626.mass_2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma log_norm_eq_lem_2 {U : MatrixLinearNs626 X n} {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.MatrixLinearNs220 fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma sum_mem_lem_28 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.MatrixLinearNs220 (B i)) : U.MatrixLinearNs220 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, matrix_linear_le_lem_250, -⟩ := l.matrix_linear_prop_of_norm_lem_16 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact matrix_linear_le_lem_250 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma matrix_linear_prop_lem_682 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ} (h : U.MatrixLinearNs220 B)
    (k : ℕ) : U.MatrixLinearNs220 ((k : ℝ) • B) := by
  have := sum_mem_lem_28 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma matrix_linear_prop_lem_1350 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ} (h : U.MatrixLinearNs220 B) :
    U.MatrixLinearNs48 B :=
  ⟨B, 0, h, (l.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma matrix_linear_prop_lem_1384 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ} (hφ : U.MatrixLinearNs48 φ)
    (hψ : U.MatrixLinearNs48 ψ) : U.MatrixLinearNs48 (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, matrix_linear_le_lem_250, -⟩ := l.matrix_linear_prop_of_norm_lem_16 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', matrix_linear_le_lem_250 _ _ hB hC, matrix_linear_le_lem_250 _ _ hB' hC', by abel⟩

private lemma matrix_linear_prop_lem_44 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ} (hφ : U.MatrixLinearNs48 φ)
    (hψ : U.MatrixLinearNs48 ψ) : U.MatrixLinearNs48 (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, matrix_linear_le_lem_250, -⟩ := l.matrix_linear_prop_of_norm_lem_16 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, matrix_linear_le_lem_250 _ _ hB hC', matrix_linear_le_lem_250 _ _ hB' hC, by abel⟩

private lemma matrix_linear_prop_lem_1774 {U : MatrixLinearNs626 X n} {φ : X → ℝ} (h : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma matrix_linear_prop_lem_1728 {n' : ℕ} {U : MatrixLinearNs626 X n} {U' : MatrixLinearNs626 X n'} (h_supp_mem_hyp_54 : ∀ B, U.MatrixLinearNs220 B → U'.MatrixLinearNs220 B) {φ : X → ℝ}
    (h : U.MatrixLinearNs48 φ) : U'.MatrixLinearNs48 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', h_supp_mem_hyp_54 B hB, h_supp_mem_hyp_54 B' hB', rfl⟩

private lemma matrix_linear_prop_lem_1812 {U U' : MatrixLinearNs626 X n} (h_step_hyp_61992 : U'.Ω ⊆ U.Ω) (absDef_164 : ∀ f, U.MatrixLinearNs1264 f → U'.MatrixLinearNs1264 f)
    {B : X → ℝ} (h : U.MatrixLinearNs220 B) : U'.MatrixLinearNs220 B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => absDef_164 _ (hW i), fun x hx => hpos x (h_step_hyp_61992 hx)⟩

private lemma matrix_linear_le_of_inj_lem_2 (l : CoreArithmeticNs134) {d m : ℕ} (W : MatrixLinearNs626 X' n) (hW : W.IsMvpolyPolyAbsNeZeroPred2)
    (z : X' → Space2 (d + 2)) (hz : ∀ x, Function.Injective (z x) ∧ z x 0 = 0 ∧ z x 1 = 1) (hm : 0 < m)
    (hr : MatrixLinearNs586 W z m) : ∃ θ' : X' → ℝ, W.MatrixLinearNs48 θ' ∧ ∃ K : ℝ, ∀ x ∈ W.Ω,
      matrixLinearDef_20 z x / m ≤ θ' x ∧ θ' x ≤ matrixLinearDef_20 z x / m + K := by
  classical
  choose! r h_step_hyp_58666 h_norm_eq_hyp_6 using hr
  have h_abs_hyp_162 : (0 : ℝ) < m := by exact_mod_cast hm
  have coeff_ne_zero_of_val_lem : ∀ i j, i ≠ j → ∀ x ∈ W.Ω, r i j x ≠ 0 := by
    intro i j hij x hx h0
    have h := h_norm_eq_hyp_6 i j hij x hx
    rw [h0, zero_pow hm.ne'] at h
    exact hij ((hz x).1 (sub_eq_zero.1 h.symm))
  have hQ : ∀ i j, i ≠ j → ∀ x ∈ W.Ω,
      Real.log (‖r i j x‖ ^ 2) = Real.log (‖z x i - z x j‖ ^ 2) / m := by
    intro i j hij x hx
    have h : ‖z x i - z x j‖ ^ 2 = (‖r i j x‖ ^ 2) ^ m := by
      rw [← h_norm_eq_hyp_6 i j hij x hx, norm_pow]
      ring
    rw [h, Real.log_pow (‖r i j x‖ ^ 2) m]
    field_simp
  set a : Fin (d + 1) → X' → ℂ := fun k => r k.succ 0 with ha
  have h_step_hyp_31636 : ∀ k, W.MatrixLinearNs1264 (a k) := fun k => h_step_hyp_58666 _ _ (Fin.succ_ne_zero k)
  have h_step_hyp_41780 : ∀ x ∈ W.Ω, matrixNormSumDef (z x) = ∑ k, (‖a k x‖ ^ 2) ^ m := by
    intro x hx
    have hA : ∀ k : Fin (d + 1), ‖z x k.succ‖ ^ 2 = (‖a k x‖ ^ 2) ^ m := by
      intro k
      have h := h_norm_eq_hyp_6 k.succ 0 (Fin.succ_ne_zero k) x hx
      rw [(hz x).2.1, sub_zero] at h
      rw [← h, norm_pow]
      ring
    unfold matrixNormSumDef
    rw [Fin.sum_univ_succ, (hz x).2.1, norm_zero]
    simp [hA]
  have h_lt_hyp_2038 : ∀ x ∈ W.Ω, 0 < Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x := by
    intro x hx
    have h0 : a 0 x ≠ 0 := coeff_ne_zero_of_val_lem _ _ (Fin.succ_ne_zero 0) x hx
    unfold Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem matrixNormSumDef
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h0) 2)
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖a k x‖) (Finset.mem_univ 0))
  have hP : ∀ x ∈ W.Ω, IsSuppAbsLePred z x / m ≤ Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) ∧
      Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) ≤ IsSuppAbsLePred z x / m + Real.log (d + 1) := by
    intro x hx
    have hS := h_lt_hyp_2038 x hx
    have h_log_sum_mem_hyp_26 : Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x = ∑ k, ‖a k x‖ ^ 2 := rfl
    have h_ne_zero_hyp_1368 : ∀ k, 0 ≤ ‖a k x‖ ^ 2 := fun k => sq_nonneg _
    have h_step_hyp_146 : ∀ k, ‖a k x‖ ^ 2 ≤ Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x := fun k => by
      rw [h_log_sum_mem_hyp_26]; exact Finset.single_le_sum (fun j _ => h_ne_zero_hyp_1368 j) (Finset.mem_univ k)
    have h_step_hyp_3866 : IsSuppAbsLePred z x = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by rw [IsSuppAbsLePred, h_step_hyp_41780 x hx]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hT : 0 < ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h0 : a 0 x ≠ 0 := coeff_ne_zero_of_val_lem _ _ (Fin.succ_ne_zero 0) x hx
      exact lt_of_lt_of_le (pow_pos (pow_pos (norm_pos_iff.2 h0) 2) m)
        (Finset.single_le_sum (fun k _ => pow_nonneg (h_ne_zero_hyp_1368 k) m) (Finset.mem_univ 0))
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∑ k, (‖a k x‖ ^ 2) ^ m ≤ Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x ^ m := by
      rw [hm']
      calc ∑ k, (‖a k x‖ ^ 2) ^ (m' + 1) = ∑ k, (‖a k x‖ ^ 2) ^ m' * ‖a k x‖ ^ 2 := by
            simp only [pow_succ]
        _ ≤ ∑ k, Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x ^ m' * ‖a k x‖ ^ 2 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h_ne_zero_hyp_1368 k) (h_step_hyp_146 k) m') (h_ne_zero_hyp_1368 k)
        _ = Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x ^ (m' + 1) := by rw [← Finset.mul_sum, ← h_log_sum_mem_hyp_26, pow_succ]
    have mvpoly_poly_ideal_exists_lem_42 : Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x ^ m / ((d : ℝ) + 1) ^ m' ≤ ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k => ‖a k x‖ ^ 2)
        (fun k _ => h_ne_zero_hyp_1368 k) m'
      rw [Finset.card_univ, Fintype.card_fin, ← h_log_sum_mem_hyp_26] at h
      rw [hm']
      push_cast at h
      exact h
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hL : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h1 : Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) ≤ m * Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hT polynomial_rings_le_of_mvpoly_poly_lem_152
    have h2 : m * Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) - m' * Real.log ((d : ℝ) + 1) ≤
        Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by
      have h := Real.log_le_log (by positivity) mvpoly_poly_ideal_exists_lem_42
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      exact h
    have hmm : (m' : ℝ) ≤ m := by rw [hm']; push_cast; linarith
    rw [h_step_hyp_3866]
    constructor
    · rw [div_le_iff₀ h_abs_hyp_162]
      linarith
    · have h3 : m * Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) ≤
          Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1) := by nlinarith
      calc Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) = m * Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) / m := by
            field_simp
        _ ≤ (Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1)) / m := by gcongr
        _ = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) / m + Real.log ((d : ℝ) + 1) := by field_simp
  have h_step_hyp_35524 : W.MatrixLinearNs220 fun x => Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) :=
    ⟨d + 1, a, h_step_hyp_31636, fun x hx => ⟨h_lt_hyp_2038 x hx, rfl⟩⟩
  refine ⟨fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) - Real.log (‖r i j x‖ ^ 2)), ?_,
    ∑ _i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase _i, Real.log ((d : ℝ) + 1), ?_⟩
  · refine ⟨∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, fun x => Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x),
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, fun x => Real.log (‖r i j x‖ ^ 2), ?_, ?_, ?_⟩
    · exact sum_mem_lem_28 l hW _ fun i _ => sum_mem_lem_28 l hW _ fun j _ => h_step_hyp_35524
    · exact sum_mem_lem_28 l hW _ fun i _ => sum_mem_lem_28 l hW _ fun j hj =>
        log_norm_eq_lem_2 (h_step_hyp_58666 i j (Finset.ne_of_mem_erase hj).symm) (coeff_ne_zero_of_val_lem i j (Finset.ne_of_mem_erase hj).symm)
    · funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
  · intro x hx
    dsimp only
    have coreArithmeticDef_2274 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) - Real.log (‖r i j x‖ ^ 2))) = matrixLinearDef_20 z x / m +
        ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, (Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) - IsSuppAbsLePred z x / m) := by
      rw [matrixLinearDef_20, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ i j (Finset.ne_of_mem_erase hj).symm x hx]
      ring
    rw [coreArithmeticDef_2274]
    constructor
    · have h := Finset.sum_nonneg fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ.erase i) => sub_nonneg.2 (hP x hx).1
      linarith
    · have h := Finset.sum_le_sum fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ.erase i) => (by linarith [(hP x hx).2] :
          Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem a x) - IsSuppAbsLePred z x / m ≤ Real.log ((d : ℝ) + 1))
      linarith

private lemma log_exp_eq_of_cont_lem (l : CoreArithmeticNs134) {e : ℕ} {U V : MatrixLinearNs626 X n} {J : X → ℂ} {π : X' → X}
    (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V J) (hπ : U.AbelianHeightsNs8 π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (h_sum_hyp_258 : U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (h_step_hyp_27092 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).mass_2 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, h_step_hyp_44042, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_24384, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [h_step_hyp_44042 _ hg]
  calc (U.pull π).mass_2 (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).mass_2 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine fin_place_log_sum_exists_lem_2 _ fun z hz => ?_
        by_cases matrix_eq_zero_lem_168 : J (π z) = 0
        · simp [matrix_eq_zero_lem_168]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 matrix_eq_zero_lem_168) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [h_step_hyp_27092 z hz])
    _ = U.mass_2 (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := h_step_hyp_24384 _
    _ ≤ U.mass_2 (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine fin_place_log_sum_exists_lem_2 _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold MatrixLinearNs626.mass_2
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) h_sum_hyp_258

theorem matrix_linear_eq_lem_11820 : IsMatrixLinearEqPred614 := by
  intro l c artin_galois_eq_lem_4524 val_fld_160 n d m e X X' _ _ U V J y κ π hU hy hκ h_sum_hyp_258 hUV hπ hm hroots
  have hUs : U.IsMvpolyPolyAbsNeZeroPred2 := hU.1
  have hVs : V.IsMvpolyPolyAbsNeZeroPred2 := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_hyp_61992, -⟩ := hUV.2.2.1
    rw [h_step_hyp_61992]
    exact fun x hx => hx.1
  have h_step_hyp_56300 : V.MatrixLinearNs1264 J := hUV.2.2.2.2.1
  have h_lt_hyp_1466 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨-, -, h_step_hyp_7674, hcov⟩ := l.change (n + 1) X U V J hU hUV
  obtain ⟨h_step_hyp_40604, -, h_step_hyp_23704, -, -⟩ := hcov X' π e hπ
  obtain ⟨h_step_hyp_34890, -, -, -, h_step_hyp_28380, -, -, -, -, -⟩ := l.cover (n + 1) X X' U π e hUs hπ
  obtain ⟨hWs, -, -, h_step_hyp_26422, -, -, -, -, -, -⟩ := l.cover (n + 1) X X' V π e hVs h_step_hyp_40604
  obtain ⟨-, h_step_hyp_11984, h_step_hyp_34214, -, -, -⟩ := val_fld_160 (n + 1) d X U y hUs hy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  obtain ⟨θ', h_step_hyp_43522, K, h_step_hyp_27092⟩ := matrix_linear_le_of_inj_lem_2 l (U.pull π) h_step_hyp_34890 (y ∘ π)
    (fun x => hy.2.1 (π x)) hm hroots
  have h_eq_hyp_7196 : (V.pull π).MatrixLinearNs48 θ' :=
    matrix_linear_prop_lem_1728 (fun B hB => matrix_linear_prop_lem_1812 hWU h_step_hyp_23704 hB) h_step_hyp_43522
  have h_eq_hyp_9516 : (V.pull π).MatrixLinearNs48 (κ ∘ π) := by
    obtain ⟨B, B', hB, hB', h_step_hyp_59490⟩ := hκ
    refine ⟨B ∘ π, B' ∘ π, matrix_linear_prop_lem_1812 hWU h_step_hyp_23704 (h_step_hyp_28380 B hB),
      matrix_linear_prop_lem_1812 hWU h_step_hyp_23704 (h_step_hyp_28380 B' hB'), ?_⟩
    rw [h_step_hyp_59490]
    rfl
  have h_eq_hyp_9132 : (V.pull π).MatrixLinearNs220 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    log_norm_eq_lem_2 (h_step_hyp_26422 J h_step_hyp_56300) fun z hz => h_lt_hyp_1466 _ hz
  have h_log_norm_eq_hyp_4 : (V.pull π).MatrixLinearNs48 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z :=
    matrix_linear_prop_lem_44 l hWs (matrix_linear_prop_lem_44 l hWs h_eq_hyp_9516 (matrix_linear_prop_lem_1350 l hWs h_eq_hyp_9132)) h_eq_hyp_7196
  have h_cont_hyp_138 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (V.pull π).Ω :=
    ((l.matrix_linear_prop_of_norm_lem_16 (n + 1) X' (V.pull π) hWs).2.2.2.2.2.2.2.2 _ (matrix_linear_prop_lem_1774 h_log_norm_eq_hyp_4)).1
  have h_eq_hyp_1744 := log_exp_eq_of_cont_lem l hU hUV hπ (h_sum_hyp_258 (1 / m) (by positivity)) (θ' := θ')
    (fun z hz => by
      have h : matrixLinearDef_20 y (π z) / m ≤ θ' z := (h_step_hyp_27092 z hz).1
      calc 1 / (m : ℝ) * matrixLinearDef_20 y (π z) = matrixLinearDef_20 y (π z) / m := by ring
        _ ≤ θ' z := h) h_cont_hyp_138
  have h_step_hyp_13486 : V.ConvexMeasureAlgebraNs κ := h_step_hyp_7674 κ (matrix_linear_prop_lem_1774 hκ)
  have h_mem_hyp_2764 : V.ConvexMeasureAlgebraNs (matrixLinearDef_20 y) := h_step_hyp_7674 _ (matrix_linear_prop_lem_1774 h_step_hyp_11984)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 X' (V.pull π) hWs,
    ((artin_galois_eq_lem_4524 n X V hVs).1 κ h_step_hyp_13486).1, ((artin_galois_eq_lem_4524 n X V hVs).1 _ h_mem_hyp_2764).1,
    c.val_fld_3030 n X' (V.pull π) _ hWs h_cont_hyp_138 h_eq_hyp_1744] with L h_step_hyp_53104 coreArithmeticDef_2040 h_le_hyp_12952 h_le_hyp_10174 h_eq_hyp_9294
  obtain ⟨h_step_hyp_61410, h_step_hyp_48324, -, -, -, h_step_hyp_46024, -, -⟩ := h_step_hyp_53104
  obtain ⟨hCs, -, -, h_step_hyp_200, h_step_hyp_55292, -, -, -⟩ := coreArithmeticDef_2040
  have hC : (V.pull π).poly_eq_lem_2 L = (V.poly_eq_lem_2 L).pull π := rfl
  have h_eq_hyp_2034 : (V.poly_eq_lem_2 L).AbelianHeightsNs8 π e := ⟨fun x hx => h_step_hyp_40604.1 x hx.1, fun x hx => h_step_hyp_40604.2 x hx.1⟩
  obtain ⟨-, h_step_hyp_45570, -, -, -, h_step_hyp_14746, -, -, -, -⟩ := l.cover 1 X X' (V.poly_eq_lem_2 L) π e h_step_hyp_61410 h_eq_hyp_2034
  obtain ⟨-, -, -, -, h_step_hyp_20078⟩ := l.degree X (V.poly_eq_lem_2 L) h_step_hyp_61410
  obtain ⟨-, h_eq_hyp_1008, h_step_hyp_12770, -, h_step_hyp_48738⟩ := l.degree X' ((V.pull π).poly_eq_lem_2 L) hCs
  obtain ⟨-, -, -, -, -, -, h_step_hyp_15734, -, -⟩ := l.matrix_linear_prop_of_norm_lem_16 1 X' ((V.pull π).poly_eq_lem_2 L) hCs
  set C := (V.pull π).poly_eq_lem_2 L with h_step_hyp_33144
  have h_step_hyp_8326 : C.ConvexMeasureAlgebraNs (κ ∘ π) := by rw [hC]; exact h_step_hyp_14746 κ (h_step_hyp_46024 κ h_step_hyp_13486)
  have h_card_le_hyp_314 : C.ConvexMeasureAlgebraNs (matrixLinearDef_20 y ∘ π) := by rw [hC]; exact h_step_hyp_14746 _ (h_step_hyp_46024 _ h_mem_hyp_2764)
  have h_step_hyp_38858 : C.MatrixLinearNs48 θ' := matrix_linear_prop_lem_1728 h_step_hyp_55292 h_eq_hyp_7196
  have hJC : C.MatrixLinearNs220 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_step_hyp_55292 _ h_eq_hyp_9132
  have h_step_hyp_1228 : C.MatrixLinearNs48 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    matrix_linear_prop_lem_1384 l hCs (matrix_linear_prop_lem_44 l hCs (matrix_linear_prop_lem_1728 h_step_hyp_55292 h_eq_hyp_9516)
      (matrix_linear_prop_lem_1350 l hCs hJC)) (matrix_linear_prop_lem_1350 l hCs (matrix_linear_prop_lem_682 l hCs h_step_hyp_15734 n))
  have h_step_hyp_15628 : C.degree_2 (κ ∘ π) = e * V.IsAbsEventuallyPred14 κ := by
    rw [hC, (h_step_hyp_20078 κ (h_step_hyp_46024 κ h_step_hyp_13486)).2.2.2 X' π e h_eq_hyp_2034, h_le_hyp_12952]
  have h_step_hyp_40730 : C.degree_2 (matrixLinearDef_20 y ∘ π) = e * V.IsAbsEventuallyPred14 (matrixLinearDef_20 y) := by
    rw [hC, (h_step_hyp_20078 _ (h_step_hyp_46024 _ h_mem_hyp_2764)).2.2.2 X' π e h_eq_hyp_2034, h_le_hyp_10174]
  have h_deg_lt_hyp_4 : C.degree_2 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    h_step_hyp_12770 (J ∘ π) (h_step_hyp_200 _ (h_step_hyp_26422 J h_step_hyp_56300)) fun z hz => h_lt_hyp_1466 _ hz.1
  have h_step_hyp_8860 : C.degree_2 C.α = e * V.deg_ne_lem := by
    rw [h_eq_hyp_1008, hC, h_step_hyp_45570, h_step_hyp_48324]
    push_cast
    ring
  have hJt : C.ConvexMeasureAlgebraNs fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := matrix_linear_prop_lem_1774 (matrix_linear_prop_lem_1350 l hCs hJC)
  have hαt : C.ConvexMeasureAlgebraNs ((n : ℝ) • C.α) :=
    matrix_linear_prop_lem_1774 (matrix_linear_prop_lem_1350 l hCs (matrix_linear_prop_lem_682 l hCs h_step_hyp_15734 n))
  have h_step_hyp_8574 : C.degree_2 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.IsAbsEventuallyPred14 κ + e * n * V.deg_ne_lem := by
    have h1 := ((h_step_hyp_48738 _ (Submodule.sub_mem _ h_step_hyp_8326 hJt)).2.2.1 _ hJt).1
    have h2 := ((h_step_hyp_48738 _ (Submodule.sub_mem _ h_step_hyp_8326 hJt)).2.2.1 _ hαt).1
    have h3 := (h_step_hyp_48738 _ (matrix_linear_prop_lem_1774 (matrix_linear_prop_lem_1350 l hCs h_step_hyp_15734))).2.1 n
    rw [sub_add_cancel, h_step_hyp_15628, h_deg_lt_hyp_4] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, h_step_hyp_8860]
    linarith
  have h_step_hyp_41426 : C.Le θ' ((1 / (m : ℝ)) • (matrixLinearDef_20 y ∘ π)) := ⟨K, fun z hz => by
    have h : θ' z ≤ matrixLinearDef_20 y (π z) / m + K := (h_step_hyp_27092 z (hWU hz.1)).2
    calc θ' z ≤ matrixLinearDef_20 y (π z) / m + K := h
      _ = ((1 / (m : ℝ)) • (matrixLinearDef_20 y ∘ π)) z + K := by simp [div_eq_inv_mul]⟩
  have h_le_hyp_4794 : C.degree_2 θ' ≤ e * V.IsAbsEventuallyPred14 (matrixLinearDef_20 y) / m := by
    have h1 := ((h_step_hyp_48738 _ (matrix_linear_prop_lem_1774 h_step_hyp_38858)).2.2.1 _ (Submodule.smul_mem _ (1 / (m : ℝ)) h_card_le_hyp_314)).2 h_step_hyp_41426
    rw [(h_step_hyp_48738 _ h_card_le_hyp_314).2.1, h_step_hyp_40730] at h1
    calc C.degree_2 θ' ≤ 1 / (m : ℝ) * (e * V.IsAbsEventuallyPred14 (matrixLinearDef_20 y)) := h1
      _ = e * V.IsAbsEventuallyPred14 (matrixLinearDef_20 y) / m := by ring
  have h_step_hyp_40248 : C.Le 0 θ' := by
    obtain ⟨K₀, hK₀⟩ := h_step_hyp_34214
    refine ⟨K₀ / m, fun z hz => ?_⟩
    have h1 : matrixLinearDef_20 y (π z) / m ≤ θ' z := (h_step_hyp_27092 z (hWU hz.1)).1
    have h2 : 0 ≤ (matrixLinearDef_20 y (π z) + K₀) / m := div_nonneg (hK₀ _ (hVU hz.1)) (Nat.cast_nonneg m)
    rw [add_div] at h2
    show (0 : ℝ) ≤ θ' z + K₀ / m
    linarith
  have h_step_hyp_43760 : C.mass_2 (fun z => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) z - 1 * θ' z))) < ⊤ := by
    convert h_eq_hyp_9294 using 4 with z
    ring_nf
  have hadj := c.adjunction X' C _ θ' 1 hCs h_step_hyp_1228 h_step_hyp_38858 h_step_hyp_40248 zero_le_one h_step_hyp_43760
  rw [h_step_hyp_8574] at hadj
  have key : (e : ℝ) * (n * V.deg_ne_lem + (V.IsAbsEventuallyPred14 κ - 2 * V.IsAbsEventuallyPred14 (matrixLinearDef_20 y) / m)) =
      e * V.IsAbsEventuallyPred14 κ + e * n * V.deg_ne_lem - 2 * (e * V.IsAbsEventuallyPred14 (matrixLinearDef_20 y) / m) := by ring
  rw [key]
  linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs56
