module
public import Proofs.MatrixLinear.CorollariesMatrixLinearNs280
import Proofs.AbelianHeights.CorollariesAbelianHeights82
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Topology

variable {p : ℕ} [Fact p.Prime]

def IsMatrixCardZmodExistsPred (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 1]

private lemma complex_analytic_exists_of_matrix_card_lem {ι : Type*} [Fintype ι] (hι : Fintype.card ι < p)
    (U : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ a, a ≠ 0 → ∃ i, M *ᵥ a = U i *ᵥ a) : ∃ i, M = U i := by
  choose f hf using fun t : ZMod p => h ![1, t] (fun e => by simpa using congrFun e 0)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rwa [ZMod.card])
  refine ⟨f s, ?_⟩
  have hs := hf s
  have ht := e ▸ hf t
  have row : ∀ i, M i 0 = U (f s) i 0 ∧ M i 1 = U (f s) i 1 := by
    intro i
    have a := congrFun hs i
    have b := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at a b
    have h1 : M i 1 = U (f s) i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination a - b)
    exact ⟨by linear_combination a - s * h1, h1⟩
  ext i j
  fin_cases j
  · exact (row i).1
  · exact (row i).2

theorem complex_analytic_eq_lem_694 : Complex.exp (2 * π * Complex.I / 3) = (ρ : ℂ) := by
  have h : (2 * π * Complex.I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ρ]

private lemma complex_analytic_eq_lem_532 (τ : ℍ) :
    (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, Complex.ofReal_one, inv_neg, add_comm]

private lemma complex_analytic_ne_zero_lem_46 : (ρ : ℂ) + 1 ≠ 0 := fun h =>
  pow_ne_zero 2 ρ.ne_zero (by linear_combination ρ_sq - h)

private lemma complex_analytic_ne_lem_2 : (ρ : ℂ) ^ 2 ≠ 1 := fun h => by
  have h1 : (ρ : ℂ) = -2 := by linear_combination ρ_sq - h
  have h2 := ρ_sq
  rw [h1] at h2
  norm_num at h2

private lemma complex_analytic_eq_lem_774 : (ModularGroup.S * ModularGroup.T) • ρ = ρ := by
  ext
  rw [complex_analytic_eq_lem_532]
  have := complex_analytic_ne_zero_lem_46
  field_simp
  linear_combination -ρ_sq

private lemma zmod_eq_lem_812 :
    (ModularGroup.S * ModularGroup.T).1.map ((↑) : ℤ → ZMod p) = IsMatrixCardZmodExistsPred p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [IsMatrixCardZmodExistsPred, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma complex_analytic_eq_of_zmod_lem_10 (u : Fin 2 → ZMod p) :
    IsMatrixCardZmodExistsPred p *ᵥ (IsMatrixCardZmodExistsPred p).adjugate *ᵥ u = u := by
  rw [mulVec_mulVec, mul_adjugate]
  simp [IsMatrixCardZmodExistsPred, det_fin_two]

private lemma complex_analytic_eq_zero_lem_38 : abelianHeightsDef_82 (ModularGroup.S * ModularGroup.T) ρ = ρ + 1 := by
  simp [abelianHeightsDef_82, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma matrix_linear_eq_zero_lem_1296 : abelianHeightsDef_246 ρ = 0 := by
  have h := (abelian_heights_eq_lem_1330 (ModularGroup.S * ModularGroup.T) ρ).1
  rw [complex_analytic_eq_lem_774, complex_analytic_eq_zero_lem_38] at h
  refine (mul_eq_zero.1 (?_ : ((ρ : ℂ) ^ 2 - 1) * abelianHeightsDef_246 ρ = 0)).resolve_left
    (sub_ne_zero.2 complex_analytic_ne_lem_2)
  linear_combination -h - abelianHeightsDef_246 ρ * ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq

private lemma zmod_ne_zero_lem_82 : abelianHeightsDef_328 ρ ≠ 0 := fun h =>
  discr_ne_zero_lem_16 ρ (by simp [abelianHeightsDef_74, h, matrix_linear_eq_zero_lem_1296])

private lemma complex_analytic_eq_of_zmod_lem_4 (u : Fin 2 → ZMod p) (τ : ℍ) : zmodZmodDef_50 p (-u) τ = zmodZmodDef_50 p u τ := by
  have h := zmod_eq_of_prime_lem_52 p (-1) u τ
  have hM : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, ModularGroup.SL_neg_smul, one_smul, neg_mulVec, one_mulVec] at h
  simpa [abelianHeightsDef_82] using h

private lemma complex_analytic_eq_of_zmod_lem_6 (u : Fin 2 → ZMod p) :
    zmodZmodDef_50 p ((IsMatrixCardZmodExistsPred p).adjugate *ᵥ u) ρ = (ρ : ℂ) ^ 2 * zmodZmodDef_50 p u ρ := by
  have h := zmod_eq_of_prime_lem_52 p (ModularGroup.S * ModularGroup.T) ((IsMatrixCardZmodExistsPred p).adjugate *ᵥ u) ρ
  rw [zmod_eq_lem_812, complex_analytic_eq_of_zmod_lem_10, complex_analytic_eq_lem_774, complex_analytic_eq_zero_lem_38] at h
  rw [h]
  linear_combination (-zmodZmodDef_50 p ((IsMatrixCardZmodExistsPred p).adjugate *ᵥ u) ρ * ((ρ : ℂ) ^ 2 + ρ - 1)) * ρ_sq

private lemma matrix_linear_eq_of_prime_zmod_lem_10 (hS : IsPrimeZmodExistsPred22) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : zmodZmodDef_50 p a ρ = zmodZmodDef_50 p b ρ) : a = b ∨ a = -b := by
  by_contra coeff_ne_zero_of_val_lem
  rw [not_or] at coeff_ne_zero_of_val_lem
  exact (hS p a b ha hb coeff_ne_zero_of_val_lem.1 coeff_ne_zero_of_val_lem.2).1 ρ h

private lemma complex_analytic_ne_zero_of_zmod_lem_2 {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    (IsMatrixCardZmodExistsPred p).adjugate *ᵥ u ≠ 0 := fun h =>
  hu (by rw [← complex_analytic_eq_of_zmod_lem_10 u, h, mulVec_zero])

private lemma complex_analytic_ne_zero_of_zmod_lem (hS : IsPrimeZmodExistsPred22) (hp : 3 < p) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : zmodZmodDef_50 p u ρ ≠ 0 := by
  intro h0
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)))
      (by omega)
  have key : u 0 = 0 → u 1 = 0 → False := fun h0 h1 =>
    hu (by ext i; fin_cases i <;> simp [h0, h1])
  have h_step_hyp_53306 : (IsMatrixCardZmodExistsPred p).adjugate *ᵥ u = ![u 0 + u 1, -u 0] := by
    ext i
    fin_cases i <;> simp [IsMatrixCardZmodExistsPred, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  rcases matrix_linear_eq_of_prime_zmod_lem_10 hS (complex_analytic_ne_zero_of_zmod_lem_2 hu) hu
    (by rw [complex_analytic_eq_of_zmod_lem_6, h0, mul_zero]) with e | e <;> rw [h_step_hyp_53306] at e
  · have e0 : u 0 + u 1 = u 0 := congrFun e 0
    have e1 : -u 0 = u 1 := congrFun e 1
    exact key (by linear_combination -e1 - e0) (by linear_combination e0)
  · have e0 : u 0 + u 1 = -u 0 := congrFun e 0
    have e1 : -u 0 = -u 1 := congrFun e 1
    have h : u 0 = 0 := mul_left_cancel₀ h3 (by linear_combination e0 - e1)
    exact key h (by linear_combination e1 + h)

def matrixZmodDef_38 (p : ℕ) (i : Bool × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  if i.1 then -IsMatrixCardZmodExistsPred p ^ i.2.val else IsMatrixCardZmodExistsPred p ^ i.2.val

private lemma complex_analytic_eq_of_matrix_zmod_lem_4 (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

theorem matrix_zmod_exists_lem (hS : IsPrimeZmodExistsPred22) (hp : 6 < p) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      absZmodDef_24 2 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = absZmodDef_24 2 p u ρ) :
    ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = matrixZmodDef_38 p i := by
  have hadj : ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = (matrixZmodDef_38 p i).adjugate := by
    refine complex_analytic_exists_of_matrix_card_lem (by simpa using hp) _ _ fun u hu => ?_
    have hu' := matrix_zmod_ne_zero_lem_4 h hu
    have h3 := hh u hu
    simp only [absZmodDef_24, div_left_inj' (discr_ne_zero_lem_16 ρ),
      mul_right_inj' zmod_ne_zero_lem_82] at h3
    have h_mem_hyp_3830 : ∀ j : Fin 3, (IsMatrixCardZmodExistsPred p ^ j.val).adjugate *ᵥ u ≠ 0 →
        zmodZmodDef_50 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ =
          zmodZmodDef_50 p ((IsMatrixCardZmodExistsPred p ^ j.val).adjugate *ᵥ u) ρ →
        ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u =
          (matrixZmodDef_38 p i).adjugate *ᵥ u := by
      intro j hj e
      rcases matrix_linear_eq_of_prime_zmod_lem_10 hS hu' hj e with e' | e'
      · exact ⟨(false, j), by simpa [matrixZmodDef_38] using e'⟩
      · exact ⟨(true, j), by rw [e', matrixZmodDef_38, ite_eq_left rfl, complex_analytic_eq_of_matrix_zmod_lem_4, neg_mulVec]⟩
    have hsq : (IsMatrixCardZmodExistsPred p ^ 2).adjugate *ᵥ u =
        (IsMatrixCardZmodExistsPred p).adjugate *ᵥ (IsMatrixCardZmodExistsPred p).adjugate *ᵥ u := by
      rw [sq, adjugate_mul_distrib, mulVec_mulVec]
    generalize hx : zmodZmodDef_50 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = x at h3 h_mem_hyp_3830
    have hfac : (x - zmodZmodDef_50 p u ρ) * (x - (ρ : ℂ) ^ 2 * zmodZmodDef_50 p u ρ) *
        (x - (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * zmodZmodDef_50 p u ρ)) = 0 := by
      generalize zmodZmodDef_50 p u ρ = y at h3
      have hr : (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * y) = ρ * y := by
        linear_combination y * ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
      rw [hr]
      linear_combination h3 + (x - y) * (-x * y + y ^ 2 * ((ρ : ℂ) - 1)) * ρ_sq
    rcases mul_eq_zero.1 hfac with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact h_mem_hyp_3830 0 (by simpa using hu) (by simpa using sub_eq_zero.1 e)
      · exact h_mem_hyp_3830 1 (by simpa using complex_analytic_ne_zero_of_zmod_lem_2 hu)
          (by rw [Fin.val_one, pow_one, complex_analytic_eq_of_zmod_lem_6]; exact sub_eq_zero.1 e)
    · refine h_mem_hyp_3830 2 ?_ ?_
      · change (IsMatrixCardZmodExistsPred p ^ 2).adjugate *ᵥ u ≠ 0
        rw [hsq]
        exact complex_analytic_ne_zero_of_zmod_lem_2 (complex_analytic_ne_zero_of_zmod_lem_2 hu)
      · change x = zmodZmodDef_50 p ((IsMatrixCardZmodExistsPred p ^ 2).adjugate *ᵥ u) ρ
        rw [hsq, complex_analytic_eq_of_zmod_lem_6, complex_analytic_eq_of_zmod_lem_6]
        exact sub_eq_zero.1 e
  obtain ⟨i, hi⟩ := hadj
  refine ⟨i, ?_⟩
  simpa [adjugate_adjugate] using congrArg adjugate hi

theorem complex_analytic_eq_of_zmod_lem_16 (hE : IsPrimeZmodExistsPred2) (i : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : AnalyticAt ℂ (fun z => absZmodDef_24 i p u (ofComplex z)) (ρ : ℂ) := by
  obtain ⟨β, -, hβ, -⟩ := hE i p u hu
  have hM : (abelianHeightsDef_274 i p : ℂ) ≠ 0 := by
    simp [abelianHeightsDef_274, (Fact.out : p.Prime).ne_zero]
  have h := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos)
  have h' := (analyticAt_const (v := (abelianHeightsDef_274 i p : ℂ)⁻¹)).mul h
  convert h' using 1
  funext z
  simp [hM]

omit [Fact p.Prime] in
theorem zmod_eq_zero_lem_38 (u : Fin 2 → ZMod p) : absZmodDef_24 0 p u ρ = 0 := by
  simp [absZmodDef_24, matrix_linear_eq_zero_lem_1296]

noncomputable def IsDerivZmodZmodNeZeroPred (u : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => absZmodDef_24 0 p u (ofComplex z)) (ρ : ℂ)

theorem matrix_linear_ne_zero_of_zmod_lem (hE : IsPrimeZmodExistsPred2) (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (hR : IsPrimeZmodEqPred12) (hO : IsAnalyticOrderEqZeroPred) (hp : 3 < p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    IsDerivZmodZmodNeZeroPred u ≠ 0 := by
  have hj : discrMatrixDef ρ = 0 := by simp [← matrix_eq_zero_lem_168 ρ, zmodDef_170, matrix_linear_eq_zero_lem_1296]
  have h3 : analyticOrderAt (fun z => discrMatrixDef (ofComplex z)) (ρ : ℂ) = 3 := by simpa [hj] using hO ρ
  have h_ne_hyp_46 : AnalyticAt ℂ (fun z => discrMatrixDef (ofComplex z)) (ρ : ℂ) := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.2 (Or.inl hn)] at h3
    exact absurd h3 (by norm_num)
  have h0 := complex_analytic_eq_of_zmod_lem_16 hE 0 hu
  have h2 := complex_analytic_eq_of_zmod_lem_16 hE 2 hu
  have h_step_hyp_33546 : AnalyticAt ℂ (fun z => discrMatrixDef (ofComplex z) - 1728) (ρ : ℂ) := h_ne_hyp_46.sub analyticAt_const
  have hrel : (fun z => absZmodDef_24 0 p u (ofComplex z)) ^ 3 = (fun z => discrMatrixDef (ofComplex z)) *
      (fun z => discrMatrixDef (ofComplex z) - 1728) * fun z => absZmodDef_24 2 p u (ofComplex z) :=
    funext fun z => (hR p u (ofComplex z)).2
  have h_step_hyp_30152 := congrArg (analyticOrderAt · (ρ : ℂ)) hrel
  have e1 : analyticOrderAt (fun z => discrMatrixDef (ofComplex z) - 1728) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by simp [hj]))
  have e2 : analyticOrderAt (fun z => absZmodDef_24 2 p u (ofComplex z)) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by
      simp [absZmodDef_24, zmod_ne_zero_lem_82, discr_ne_zero_lem_16, complex_analytic_ne_zero_of_zmod_lem hS hp hu]))
  simp only [analyticOrderAt_pow h0, analyticOrderAt_mul (h_ne_hyp_46.mul h_step_hyp_33546) h2,
    analyticOrderAt_mul h_ne_hyp_46 h_step_hyp_33546, h3, e1, e2, add_zero] at h_step_hyp_30152
  intro hd
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => absZmodDef_24 0 p u (ofComplex z)) (ρ : ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · simp [zmod_eq_zero_lem_38]
    · rw [iteratedDeriv_one]
      exact hd
  have := nsmul_le_nsmul_right hle 3
  rw [h_step_hyp_30152] at this
  exact absurd this (by decide)

private lemma zmod_ne_zero_lem_54 (u : Fin 2 → ZMod p) : IsDerivZmodZmodNeZeroPred (-u) = IsDerivZmodZmodNeZeroPred u := by
  simp only [IsDerivZmodZmodNeZeroPred, absZmodDef_24, complex_analytic_eq_of_zmod_lem_4]

private lemma complex_analytic_eq_of_zmod_lem_8 (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : IsDerivZmodZmodNeZeroPred ((IsMatrixCardZmodExistsPred p).adjugate *ᵥ u) = (ρ : ℂ) ^ 2 * IsDerivZmodZmodNeZeroPred u := by
  have hfix : -((ρ : ℂ) + 1)⁻¹ = ρ := by rw [← complex_analytic_eq_lem_532, complex_analytic_eq_lem_774]
  have core_arithmetic_prop_lem_2620 : HasDerivAt (fun z : ℂ => -(z + 1)⁻¹) ((ρ : ℂ) ^ 2) ρ := by
    refine (((hasDerivAt_id (ρ : ℂ)).add_const 1).inv complex_analytic_ne_zero_lem_46).neg.congr_deriv ?_
    conv_rhs => rw [← hfix]
    simp [neg_div]
  have hout : HasDerivAt (fun z => absZmodDef_24 0 p u (ofComplex z)) (IsDerivZmodZmodNeZeroPred u)
      (-((ρ : ℂ) + 1)⁻¹) := by
    rw [hfix]
    exact (complex_analytic_eq_of_zmod_lem_16 hE 0 hu).differentiableAt.hasDerivAt
  have heq : (fun z => absZmodDef_24 0 p ((IsMatrixCardZmodExistsPred p).adjugate *ᵥ u) (ofComplex z)) =ᶠ[𝓝 (ρ : ℂ)]
      (fun z => absZmodDef_24 0 p u (ofComplex z)) ∘ fun z : ℂ => -(z + 1)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos] with z hz
    have h := hW 0 p (ModularGroup.S * ModularGroup.T) ((IsMatrixCardZmodExistsPred p).adjugate *ᵥ u) ⟨z, hz⟩
    rw [zmod_eq_lem_812, complex_analytic_eq_of_zmod_lem_10] at h
    rw [ofComplex_apply_of_im_pos hz, ← h, Function.comp_apply,
      show -(z + 1)⁻¹ = _ from (complex_analytic_eq_lem_532 ⟨z, hz⟩).symm, ofComplex_apply]
  rw [IsDerivZmodZmodNeZeroPred, heq.deriv_eq, (hout.comp (ρ : ℂ) core_arithmetic_prop_lem_2620).deriv, mul_comm]

theorem complex_analytic_eq_of_matrix_zmod_lem (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (h_step_hyp_53306 : ∀ Y, w (Y * IsMatrixCardZmodExistsPred p) = (ρ : ℂ) ^ (2 * k) * w Y) (i : Bool × Fin 3)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w Y * IsDerivZmodZmodNeZeroPred ((matrixZmodDef_38 p i).adjugate *ᵥ u) ^ k =
      w (Y * matrixZmodDef_38 p i) * IsDerivZmodZmodNeZeroPred u ^ k := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j : ℕ, (IsMatrixCardZmodExistsPred p ^ j).adjugate *ᵥ u ≠ 0 ∧
      w Y * IsDerivZmodZmodNeZeroPred ((IsMatrixCardZmodExistsPred p ^ j).adjugate *ᵥ u) ^ k =
        w (Y * IsMatrixCardZmodExistsPred p ^ j) * IsDerivZmodZmodNeZeroPred u ^ k := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, adjugate_mul_distrib, ← mulVec_mulVec, complex_analytic_eq_of_zmod_lem_8 hW hE ih.1,
        ← Matrix.mul_assoc, h_step_hyp_53306, mul_assoc, ← ih.2]
      exact ⟨complex_analytic_ne_zero_of_zmod_lem_2 ih.1, by ring⟩
  unfold matrixZmodDef_38
  split_ifs
  · rw [complex_analytic_eq_of_matrix_zmod_lem_4, neg_mulVec, zmod_ne_zero_lem_54, Matrix.mul_neg, hw]
    exact (deriv_coeff_nat_deg_le_lem_6 _).2
  · exact (deriv_coeff_nat_deg_le_lem_6 _).2

end Corollaries
