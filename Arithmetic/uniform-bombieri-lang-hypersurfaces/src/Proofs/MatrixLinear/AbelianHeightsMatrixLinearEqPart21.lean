module
public import Proofs.MatrixLinear.AbelianHeightsSubmoduleExistsPred54

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

theorem matrix_linear_eq_lem_8462 (d : ℕ) : WittSubspaceNs1122 d (0 : combinatoricsGraphDef_64 g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem WittSubspaceNs1122.add {d : ℕ} {F G : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (hG : WittSubspaceNs1122 d G) :
    WittSubspaceNs1122 d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem WittSubspaceNs1122.mul {d e : ℕ} {F G : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (hG : WittSubspaceNs1122 e G) :
    WittSubspaceNs1122 (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem WittSubspaceNs1122.smul {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (c : ℂ) :
    WittSubspaceNs1122 d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem matrix_linear_eq_lem_11614 (c : ℂ) : WittSubspaceNs1122 0 (algebraMap ℂ (combinatoricsGraphDef_64 g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem matrix_linear_eq_lem_10480 : WittSubspaceNs1122 1 (combinatoricsGraphDef_670 g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem matrix_linear_eq_lem_3666 (M : ℕ) (c : CoreArithmeticNs3768 g M) : WittSubspaceNs1122 1 (matrixSumMatrixDef_10 M c) := by
  refine ⟨fun τ => matrixDef_668 M τ c, fun x => ?_⟩
  rw [combinatorics_graph_eq_lem_210, pow_one]

theorem matrix_linear_prop_lem_2076 (M : ℕ) (E : Fin g → CoreArithmeticNs3768 g M) :
    WittSubspaceNs1122 (g + 2) (matrixDetDef_70 M E) := by
  exact ⟨fun τ => matrixDetMatrixDef_14 M τ E, combinatorics_graph_eq_lem_3500 M E⟩

private def matrixLinearDef_1294 (κ : ℂ) : matrixDef_596 g → ℂ := fun o => o.elim κ fun _ => 1

private theorem matrix_linear_eq_lem_9140 {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (κ : ℂ) {z : matrixDef_596 g → ℂ}
    (hz : z ∈ absDef_104 g) :
    MatrixLinearNs2920.extend_2 F (matrixLinearDef_1294 κ * z) = κ ^ d * MatrixLinearNs2920.extend_2 F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : matrixDef_182 (matrixLinearDef_1294 κ * z) = matrixDef_182 z := by
    simp [matrixDef_182, matrixLinearDef_1294]
  have hz' : matrixLinearDef_1294 κ * z ∈ absDef_104 g := by
    show Siegel (matrixDef_182 (matrixLinearDef_1294 κ * z))
    rw [hm]
    exact hz
  rw [MatrixLinearNs2920.matrix_linear_eq_lem_10724 F ⟨_, hz'⟩ |>.trans (hf _), MatrixLinearNs2920.matrix_linear_eq_lem_10724 F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, matrixLinearDef_1294, Option.elim_none, mul_pow]
  ring

private theorem matrix_linear_eq_lem_9344 {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : absDef_104 g) (hxy : ∀ o, x.1 o = matrixLinearDef_1294 κ o * y.1 o) (t : matrixDef_596 g) :
    (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F).1 x =
      κ ^ d * ((matrixLinearDef_1294 κ t)⁻¹ * (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : matrixLinearDef_1294 κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : matrixDef_596 g → ℂ := (matrixLinearDef_1294 κ t)⁻¹ • Pi.single t 1 with h_step_hyp_52626
  have h_step_hyp_45128 : ∀ u : ℂ, x.1 + u • Pi.single t 1 = matrixLinearDef_1294 κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, h_step_hyp_52626, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (MatrixLinearNs2920.extend_2 F) (fderiv ℂ (MatrixLinearNs2920.extend_2 F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (MatrixLinearNs2920.diff_prop_lem_32 F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (absDef_104 g : Set (matrixDef_596 g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (absDef_104 g).isOpen.mem_nhds y.2
  refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ F (F := MatrixLinearNs2920.extend_2 F)
    (fun z => (MatrixLinearNs2920.matrix_linear_eq_lem_10724 F z).symm) x ?_
  rw [MatrixLinearNs2920.matrix_linear_eq_lem_3016]
  have zmodDef_48 : fderiv ℂ (MatrixLinearNs2920.extend_2 F) y.1 v =
      (matrixLinearDef_1294 κ t)⁻¹ * fderiv ℂ (MatrixLinearNs2920.extend_2 F) y.1 (Pi.single t 1) := by
    rw [h_step_hyp_52626, map_smul, smul_eq_mul]
  rw [← zmodDef_48]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [h_step_hyp_45128 u, matrix_linear_eq_lem_9140 hF κ hu]

private theorem sum_eq_lem_206 {F : matrixDef_596 g → combinatoricsGraphDef_64 g} {d : matrixDef_596 g → ℕ}
    (h : ∀ s, WittSubspaceNs1122 (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : absDef_104 g)
    (hxy : ∀ o, x.1 o = matrixLinearDef_1294 κ o * y.1 o) :
    (MatrixLinearNs2920.matrixDetDerivDef F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (MatrixLinearNs2920.matrixDetDerivDef F).1 y := by
  have zmodDef_48 : ∀ z : absDef_104 g, (MatrixLinearNs2920.matrixDetDerivDef F).1 z =
      (Matrix.of fun s t => (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (MatrixLinearNs2920.value_2 z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (matrixLinearDef_1294 κ t)⁻¹ *
        (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, matrix_linear_eq_lem_9344 (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (matrixLinearDef_1294 κ t)⁻¹)
    (Matrix.of fun s t => (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [zmodDef_48, zmodDef_48, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [matrixLinearDef_1294]
  ring

theorem sum_prop_lem_68 {F : matrixDef_596 g → combinatoricsGraphDef_64 g} {d : matrixDef_596 g → ℕ}
    (h : ∀ s, WittSubspaceNs1122 (d s) (F s)) : WittSubspaceNs1122 (∑ s, d s + 2 * g + 2) (cardDef_72 F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (matrixDef_580 g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : absDef_104 g, matrixDef_182 y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (matrixDef_580 g))⁻¹ * (MatrixLinearNs2920.matrixDetDerivDef F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : Siegel (matrixDef_182 x.1) := x.2
  have core_arithmetic_eq_lem_15176 : ∀ G : combinatoricsGraphDef_64 g, G.1 x = MatrixLinearNs2920.value_2 x G := fun _ => rfl
  have hκ : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_670 g) = x.1 none := rfl
  rw [core_arithmetic_eq_lem_15176, cardDef_72, map_smul, map_mul, map_pow, hκ, ← core_arithmetic_eq_lem_15176, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : absDef_104 g, matrixDef_182 y.1 = matrixDef_182 x.1 ∧ y.1 none = 1 := combinatorics_graph_eq_of_matrix_lem_146 hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [sum_eq_lem_206 h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, matrixLinearDef_1294]
  | some p =>
    have := congrFun (inj_eq_lem_530 hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem matrix_linear_eq_zero_of_sum_lem_20 {D : ℕ} {G : ℕ → combinatoricsGraphDef_64 g} (h : ∀ d, WittSubspaceNs1122 d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel (matrixDef_182 x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (matrixDef_182 x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, h_step_hyp_61178⟩ := combinatorics_graph_eq_of_matrix_lem_146 hx κ
    have log_height_finrank_log_le_lem_8 := congrArg (fun F : combinatoricsGraphDef_64 g => MatrixLinearNs2920.value_2 z F) hs
    simp only [map_sum, map_zero] at log_height_finrank_log_le_lem_8
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← log_height_finrank_log_le_lem_8]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, h_step_hyp_61178]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end Arithmetic2.AbelianHeights
