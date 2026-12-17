module
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries6
import Proofs.Matrix.MatrixZmodPrime18
import Proofs.Complex.ComplexEq2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Topology

variable {p : ℕ} [Fact p.Prime]

def matrixZmodDef_33 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 1]

private lemma eq_of_matrix_zmod_lem_96 {ι : Type*} [Fintype ι] (hι : Fintype.card ι < p)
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

theorem complex_exp_eq_lem_28 : Complex.exp (2 * π * Complex.I / 3) = (ρ : ℂ) := by
  have h : (2 * π * Complex.I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ρ]

private lemma complex_eq_lem_392 (τ : ℍ) :
    (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, Complex.ofReal_one, inv_neg, add_comm]

private lemma complex_ne_zero_lem_44 : (ρ : ℂ) + 1 ≠ 0 := fun h =>
  pow_ne_zero 2 ρ.ne_zero (by linear_combination ρ_sq - h)

private lemma complex_ne_lem_3 : (ρ : ℂ) ^ 2 ≠ 1 := fun h => by
  have h1 : (ρ : ℂ) = -2 := by linear_combination ρ_sq - h
  have h2 := ρ_sq
  rw [h1] at h2
  norm_num at h2

private lemma aux_eq_lem_12510 : (ModularGroup.S * ModularGroup.T) • ρ = ρ := by
  ext
  rw [complex_eq_lem_392]
  have := complex_ne_zero_lem_44
  field_simp
  linear_combination -ρ_sq

private lemma zmod_eq_lem_183 :
    (ModularGroup.S * ModularGroup.T).1.map ((↑) : ℤ → ZMod p) = matrixZmodDef_33 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixZmodDef_33, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma matrix_eq_of_zmod_lem_9 (u : Fin 2 → ZMod p) :
    matrixZmodDef_33 p *ᵥ (matrixZmodDef_33 p).adjugate *ᵥ u = u := by
  rw [mulVec_mulVec, mul_adjugate]
  simp [matrixZmodDef_33, det_fin_two]

private lemma aux_eq_lem_7924 : complexDef_63 (ModularGroup.S * ModularGroup.T) ρ = ρ + 1 := by
  simp [complexDef_63, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma aux_eq_zero_lem_1661 : complexDef_157 ρ = 0 := by
  have h := (aux_eq_lem_6740 (ModularGroup.S * ModularGroup.T) ρ).1
  rw [aux_eq_lem_12510, aux_eq_lem_7924] at h
  refine (mul_eq_zero.1 (?_ : ((ρ : ℂ) ^ 2 - 1) * complexDef_157 ρ = 0)).resolve_left
    (sub_ne_zero.2 complex_ne_lem_3)
  linear_combination -h - complexDef_157 ρ * ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq

private lemma aux_ne_zero_lem_755 : complexDef_214 ρ ≠ 0 := fun h =>
  aux_ne_zero_lem_948 ρ (by simp [complexDef_55, h, aux_eq_zero_lem_1661])

private lemma eq_of_zmod_lem_94 (u : Fin 2 → ZMod p) (τ : ℍ) : weierstrassZmodComplexDef p (-u) τ = weierstrassZmodComplexDef p u τ := by
  have h := matrix_zmod_lem_6 p (-1) u τ
  have hM : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, ModularGroup.SL_neg_smul, one_smul, neg_mulVec, one_mulVec] at h
  simpa [complexDef_63] using h

private lemma matrix_complex_eq_of_zmod_lem (u : Fin 2 → ZMod p) :
    weierstrassZmodComplexDef p ((matrixZmodDef_33 p).adjugate *ᵥ u) ρ = (ρ : ℂ) ^ 2 * weierstrassZmodComplexDef p u ρ := by
  have h := matrix_zmod_lem_6 p (ModularGroup.S * ModularGroup.T) ((matrixZmodDef_33 p).adjugate *ᵥ u) ρ
  rw [zmod_eq_lem_183, matrix_eq_of_zmod_lem_9, aux_eq_lem_12510, aux_eq_lem_7924] at h
  rw [h]
  linear_combination (-weierstrassZmodComplexDef p ((matrixZmodDef_33 p).adjugate *ᵥ u) ρ * ((ρ : ℂ) ^ 2 + ρ - 1)) * ρ_sq

private lemma aux_sym_10221 (hS : zmodComplexDef_18) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : weierstrassZmodComplexDef p a ρ = weierstrassZmodComplexDef p b ρ) : a = b ∨ a = -b := by
  by_contra aux_sym_8036
  rw [not_or] at aux_sym_8036
  exact (hS p a b ha hb aux_sym_8036.1 aux_sym_8036.2).1 ρ h

private lemma aux_sym_6803 {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    (matrixZmodDef_33 p).adjugate *ᵥ u ≠ 0 := fun h =>
  hu (by rw [← matrix_eq_of_zmod_lem_9 u, h, mulVec_zero])

private lemma ne_zero_of_zmod_lem_8 (hS : zmodComplexDef_18) (hp : 3 < p) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : weierstrassZmodComplexDef p u ρ ≠ 0 := by
  intro h0
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)))
      (by omega)
  have key : u 0 = 0 → u 1 = 0 → False := fun h0 h1 =>
    hu (by ext i; fin_cases i <;> simp [h0, h1])
  have h_step_47203 : (matrixZmodDef_33 p).adjugate *ᵥ u = ![u 0 + u 1, -u 0] := by
    ext i
    fin_cases i <;> simp [matrixZmodDef_33, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  rcases aux_sym_10221 hS (aux_sym_6803 hu) hu
    (by rw [matrix_complex_eq_of_zmod_lem, h0, mul_zero]) with e | e <;> rw [h_step_47203] at e
  · have e0 : u 0 + u 1 = u 0 := congrFun e 0
    have e1 : -u 0 = u 1 := congrFun e 1
    exact key (by linear_combination -e1 - e0) (by linear_combination e0)
  · have e0 : u 0 + u 1 = -u 0 := congrFun e 0
    have e1 : -u 0 = -u 1 := congrFun e 1
    have h : u 0 = 0 := mul_left_cancel₀ h3 (by linear_combination e0 - e1)
    exact key h (by linear_combination e1 + h)

def matrixZmodDef_43 (p : ℕ) (i : Bool × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  if i.1 then -matrixZmodDef_33 p ^ i.2.val else matrixZmodDef_33 p ^ i.2.val

private lemma matrix_eq_of_zmod_lem_5 (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

theorem matrix_zmod_eq_lem_5 (hS : zmodComplexDef_18) (hp : 6 < p) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      zmodComplexDef_17 2 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = zmodComplexDef_17 2 p u ρ) :
    ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = matrixZmodDef_43 p i := by
  have hadj : ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = (matrixZmodDef_43 p i).adjugate := by
    refine eq_of_matrix_zmod_lem_96 (by simpa using hp) _ _ fun u hu => ?_
    have hu' := matrix_zmod_ne_zero_lem_6 h hu
    have h3 := hh u hu
    simp only [zmodComplexDef_17, div_left_inj' (aux_ne_zero_lem_948 ρ),
      mul_right_inj' aux_ne_zero_lem_755] at h3
    have h_step_49023 : ∀ j : Fin 3, (matrixZmodDef_33 p ^ j.val).adjugate *ᵥ u ≠ 0 →
        weierstrassZmodComplexDef p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ =
          weierstrassZmodComplexDef p ((matrixZmodDef_33 p ^ j.val).adjugate *ᵥ u) ρ →
        ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u =
          (matrixZmodDef_43 p i).adjugate *ᵥ u := by
      intro j hj e
      rcases aux_sym_10221 hS hu' hj e with e' | e'
      · exact ⟨(false, j), by simpa [matrixZmodDef_43] using e'⟩
      · exact ⟨(true, j), by rw [e', matrixZmodDef_43, ite_eq_left rfl, matrix_eq_of_zmod_lem_5, neg_mulVec]⟩
    have hsq : (matrixZmodDef_33 p ^ 2).adjugate *ᵥ u =
        (matrixZmodDef_33 p).adjugate *ᵥ (matrixZmodDef_33 p).adjugate *ᵥ u := by
      rw [sq, adjugate_mul_distrib, mulVec_mulVec]
    generalize hx : weierstrassZmodComplexDef p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = x at h3 h_step_49023
    have hfac : (x - weierstrassZmodComplexDef p u ρ) * (x - (ρ : ℂ) ^ 2 * weierstrassZmodComplexDef p u ρ) *
        (x - (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * weierstrassZmodComplexDef p u ρ)) = 0 := by
      generalize weierstrassZmodComplexDef p u ρ = y at h3
      have hr : (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * y) = ρ * y := by
        linear_combination y * ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
      rw [hr]
      linear_combination h3 + (x - y) * (-x * y + y ^ 2 * ((ρ : ℂ) - 1)) * ρ_sq
    rcases mul_eq_zero.1 hfac with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact h_step_49023 0 (by simpa using hu) (by simpa using sub_eq_zero.1 e)
      · exact h_step_49023 1 (by simpa using aux_sym_6803 hu)
          (by rw [Fin.val_one, pow_one, matrix_complex_eq_of_zmod_lem]; exact sub_eq_zero.1 e)
    · refine h_step_49023 2 ?_ ?_
      · change (matrixZmodDef_33 p ^ 2).adjugate *ᵥ u ≠ 0
        rw [hsq]
        exact aux_sym_6803 (aux_sym_6803 hu)
      · change x = weierstrassZmodComplexDef p ((matrixZmodDef_33 p ^ 2).adjugate *ᵥ u) ρ
        rw [hsq, matrix_complex_eq_of_zmod_lem, matrix_complex_eq_of_zmod_lem]
        exact sub_eq_zero.1 e
  obtain ⟨i, hi⟩ := hadj
  refine ⟨i, ?_⟩
  simpa [adjugate_adjugate] using congrArg adjugate hi

theorem complex_analytic_of_zmod_lem_2 (hE : zmodComplexDef_3) (i : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : AnalyticAt ℂ (fun z => zmodComplexDef_17 i p u (ofComplex z)) (ρ : ℂ) := by
  obtain ⟨β, -, hβ, -⟩ := hE i p u hu
  have hM : (aux_sym_3180 i p : ℂ) ≠ 0 := by
    simp [aux_sym_3180, (Fact.out : p.Prime).ne_zero]
  have h := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos)
  have h' := (analyticAt_const (v := (aux_sym_3180 i p : ℂ)⁻¹)).mul h
  convert h' using 1
  funext z
  simp [hM]

omit [Fact p.Prime] in
theorem eq_zero_of_zmod_lem_20 (u : Fin 2 → ZMod p) : zmodComplexDef_17 0 p u ρ = 0 := by
  simp [zmodComplexDef_17, aux_eq_zero_lem_1661]

noncomputable def zmodComplexDerivDef (u : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => zmodComplexDef_17 0 p u (ofComplex z)) (ρ : ℂ)

theorem ne_zero_of_zmod_lem (hE : zmodComplexDef_3) (hS : zmodComplexDef_18) (aux_sym_5952 : auxDef_3268)
    (hR : zmodDef_293) (hO : complexDef_539) (hp : 3 < p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    zmodComplexDerivDef u ≠ 0 := by
  have hj : aux_sym_10519 ρ = 0 := by simp [← aux_sym_5952 ρ, aux_sym_4549, aux_eq_zero_lem_1661]
  have h3 : analyticOrderAt (fun z => aux_sym_10519 (ofComplex z)) (ρ : ℂ) = 3 := by simpa [hj] using hO ρ
  have h_step_6138 : AnalyticAt ℂ (fun z => aux_sym_10519 (ofComplex z)) (ρ : ℂ) := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.2 (Or.inl hn)] at h3
    exact absurd h3 (by norm_num)
  have h0 := complex_analytic_of_zmod_lem_2 hE 0 hu
  have h2 := complex_analytic_of_zmod_lem_2 hE 2 hu
  have h_step_29536 : AnalyticAt ℂ (fun z => aux_sym_10519 (ofComplex z) - 1728) (ρ : ℂ) := h_step_6138.sub analyticAt_const
  have hrel : (fun z => zmodComplexDef_17 0 p u (ofComplex z)) ^ 3 = (fun z => aux_sym_10519 (ofComplex z)) *
      (fun z => aux_sym_10519 (ofComplex z) - 1728) * fun z => zmodComplexDef_17 2 p u (ofComplex z) :=
    funext fun z => (hR p u (ofComplex z)).2
  have h_step_26621 := congrArg (analyticOrderAt · (ρ : ℂ)) hrel
  have e1 : analyticOrderAt (fun z => aux_sym_10519 (ofComplex z) - 1728) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by simp [hj]))
  have e2 : analyticOrderAt (fun z => zmodComplexDef_17 2 p u (ofComplex z)) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by
      simp [zmodComplexDef_17, aux_ne_zero_lem_755, aux_ne_zero_lem_948, ne_zero_of_zmod_lem_8 hS hp hu]))
  simp only [analyticOrderAt_pow h0, analyticOrderAt_mul (h_step_6138.mul h_step_29536) h2,
    analyticOrderAt_mul h_step_6138 h_step_29536, h3, e1, e2, add_zero] at h_step_26621
  intro hd
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => zmodComplexDef_17 0 p u (ofComplex z)) (ρ : ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · simp [eq_zero_of_zmod_lem_20]
    · rw [iteratedDeriv_one]
      exact hd
  have := nsmul_le_nsmul_right hle 3
  rw [h_step_26621] at this
  exact absurd this (by decide)

private lemma eq_of_zmod_lem_118 (u : Fin 2 → ZMod p) : zmodComplexDerivDef (-u) = zmodComplexDerivDef u := by
  simp only [zmodComplexDerivDef, zmodComplexDef_17, eq_of_zmod_lem_94]

private lemma matrix_complex_eq_of_zmod_lem_2 (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : zmodComplexDerivDef ((matrixZmodDef_33 p).adjugate *ᵥ u) = (ρ : ℂ) ^ 2 * zmodComplexDerivDef u := by
  have hfix : -((ρ : ℂ) + 1)⁻¹ = ρ := by rw [← complex_eq_lem_392, aux_eq_lem_12510]
  have aux_sym_7472 : HasDerivAt (fun z : ℂ => -(z + 1)⁻¹) ((ρ : ℂ) ^ 2) ρ := by
    refine (((hasDerivAt_id (ρ : ℂ)).add_const 1).inv complex_ne_zero_lem_44).neg.congr_deriv ?_
    conv_rhs => rw [← hfix]
    simp [neg_div]
  have hout : HasDerivAt (fun z => zmodComplexDef_17 0 p u (ofComplex z)) (zmodComplexDerivDef u)
      (-((ρ : ℂ) + 1)⁻¹) := by
    rw [hfix]
    exact (complex_analytic_of_zmod_lem_2 hE 0 hu).differentiableAt.hasDerivAt
  have heq : (fun z => zmodComplexDef_17 0 p ((matrixZmodDef_33 p).adjugate *ᵥ u) (ofComplex z)) =ᶠ[𝓝 (ρ : ℂ)]
      (fun z => zmodComplexDef_17 0 p u (ofComplex z)) ∘ fun z : ℂ => -(z + 1)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos] with z hz
    have h := hW 0 p (ModularGroup.S * ModularGroup.T) ((matrixZmodDef_33 p).adjugate *ᵥ u) ⟨z, hz⟩
    rw [zmod_eq_lem_183, matrix_eq_of_zmod_lem_9] at h
    rw [ofComplex_apply_of_im_pos hz, ← h, Function.comp_apply,
      show -(z + 1)⁻¹ = _ from (complex_eq_lem_392 ⟨z, hz⟩).symm, ofComplex_apply]
  rw [zmodComplexDerivDef, heq.deriv_eq, (hout.comp (ρ : ℂ) aux_sym_7472).deriv, mul_comm]

theorem matrix_of_zmod_complex_lem (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (h_step_47203 : ∀ Y, w (Y * matrixZmodDef_33 p) = (ρ : ℂ) ^ (2 * k) * w Y) (i : Bool × Fin 3)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w Y * zmodComplexDerivDef ((matrixZmodDef_43 p i).adjugate *ᵥ u) ^ k =
      w (Y * matrixZmodDef_43 p i) * zmodComplexDerivDef u ^ k := by
  have aux_sym_5406 : ∀ j : ℕ, (matrixZmodDef_33 p ^ j).adjugate *ᵥ u ≠ 0 ∧
      w Y * zmodComplexDerivDef ((matrixZmodDef_33 p ^ j).adjugate *ᵥ u) ^ k =
        w (Y * matrixZmodDef_33 p ^ j) * zmodComplexDerivDef u ^ k := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, adjugate_mul_distrib, ← mulVec_mulVec, matrix_complex_eq_of_zmod_lem_2 hW hE ih.1,
        ← Matrix.mul_assoc, h_step_47203, mul_assoc, ← ih.2]
      exact ⟨aux_sym_6803 ih.1, by ring⟩
  unfold matrixZmodDef_43
  split_ifs
  · rw [matrix_eq_of_zmod_lem_5, neg_mulVec, eq_of_zmod_lem_118, Matrix.mul_neg, hw]
    exact (aux_sym_5406 _).2
  · exact (aux_sym_5406 _).2

end AuxNs3019
