import Proofs.ComplexAnalytic.PolynomialRingsNs120NormAbsNe

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs2372
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n q m N K d R : ℕ} {p : ℕ → Polynomial ℂ} {ι : Type} {e : V a → ℂ} {z : V a} {j l : Fin a} {S : Finset (Fin a)} {C κ : ℝ} {ξ : ℂ}

abbrev U (a : ℕ) := IsPolynomialRingsExistsPred124 (3 / 4) a
def idealIdealDef (e : V a → ℂ) (z : V a) (j : Fin a) (ξ : ℂ) : ℂ := e (update z j ξ)
def MatrixLinearNs1910 (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := fderiv ℂ e z (Pi.single j 1)
def IsPolyLtPred (N : ℕ) (p : ℕ → Polynomial ℂ) (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := sumPolyDef N p (idealIdealDef e z j) (z j)
theorem complex_analytic_eventually_lem_36 (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : update z j ξ ∈ U a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using x, by simpa [c] using h l]
theorem sum_ne_zero_of_abs_lem (x : -(3 / 4) < ξ.im) : ∀ᶠ η in 𝓝 ξ, -(3 / 4) < η.im := (isOpen_lt continuous_const continuous_im).mem_nhds x
theorem analytic_has_deriv_lt_lem (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : AnalyticAt ℂ (idealIdealDef e z j) ξ :=
  (o _ (complex_analytic_eventually_lem_36 h j x)).comp (analytic_cont_ne_zero_lem z j ξ)
theorem analytic_has_deriv_eq_lem (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : HasDerivAt (idealIdealDef e z j) (idealIdealDef (MatrixLinearNs1910 j e) z j ξ) ξ :=
  (o _ (complex_analytic_eventually_lem_36 h j x)).differentiableAt.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update z j ξ)
theorem analytic_cont_deriv_mem_lem (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (MatrixLinearNs1910 j e) (U a) := fun z h =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V a)).analyticAt _).comp (o z h).fderiv
theorem analytic_mem_lem_8 (i : ℕ) (o : AnalyticOnNhd ℂ e (U a)) :
    AnalyticOnNhd ℂ ((MatrixLinearNs1910 j)^[i] e) (U a) ∧ ∀ z ∈ U a, iteratedDeriv i (idealIdealDef e z j) (z j) = (MatrixLinearNs1910 j)^[i] e z := by
  induction i generalizing e with
  | zero => exact ⟨o, fun z _ => by simp [idealIdealDef]⟩
  | succ i h =>
    refine ⟨(h (analytic_cont_deriv_mem_lem o)).1, fun z c => ?_⟩
    rw [iteratedDeriv_succ', iterate_succ_apply, ← (h (analytic_cont_deriv_mem_lem o)).2 z c]
    exact EventuallyEq.iteratedDeriv_eq i ((sum_ne_zero_of_abs_lem (c j)).mono fun η x => (analytic_has_deriv_eq_lem o c j x).deriv)
theorem analytic_sum_mem_lem (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) : IsPolyLtPred N p j e z = ∑ i ∈ range N, (p i).eval (z j) * (MatrixLinearNs1910 j)^[i] e z := by
  unfold IsPolyLtPred sumPolyDef; exact sum_congr rfl fun i _ => by rw [(analytic_mem_lem_8 i o).2 z h]
theorem analytic_cont_eq_lem (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (IsPolyLtPred N p j e) (U a) :=
  AnalyticOnNhd.congr complex_analytic_le_lem_4 (fun z h => Finset.analyticAt_fun_sum _ fun i _ =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z).aeval_polynomial (p i)).mul ((analytic_mem_lem_8 i o).1 z h)) fun z h => (analytic_sum_mem_lem o h).symm
theorem sum_mem_lem_1218 (s : Finset ι) (c : ι → ℂ) {g : ℂ → ℂ} {h : ι → ℂ → ℂ} (o : ∀ t ∈ s, AnalyticAt ℂ (h t) ξ)
    (u : ∀ᶠ η in 𝓝 ξ, g η = ∑ t ∈ s, c t * h t η) : sumPolyDef N p g ξ = ∑ t ∈ s, c t * sumPolyDef N p (h t) ξ := by
  simp only [sumPolyDef, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EventuallyEq.iteratedDeriv_eq i u, iteratedDeriv_fun_sum fun t x => (analyticAt_const.fun_mul (o t x)).contDiffAt, mul_sum]
  exact sum_congr rfl fun t _ => by rw [iteratedDeriv_const_mul_field]; ring
theorem complex_analytic_eq_lem_142 {g h : ℂ → ℂ} (o : AnalyticAt ℂ g ξ) (o' : AnalyticAt ℂ h ξ) : sumPolyDef N p (g - h) ξ = sumPolyDef N p g ξ - sumPolyDef N p h ξ := by
  simp only [sumPolyDef, ← sum_sub_distrib, ← mul_sub, iteratedDeriv_sub o.contDiffAt o'.contDiffAt]
theorem complex_analytic_ne_lem_4 : idealIdealDef (IsPolyLtPred N p j e) z j = sumPolyDef N p (idealIdealDef e z j) := funext fun ξ => by
  unfold idealIdealDef IsPolyLtPred idealIdealDef; simp only [update_idem, update_self]
theorem sum_eq_lem_2462 (c : l ≠ j) : IsPolyLtPred N p l e (update z j ξ) = sumPolyDef N p (idealIdealDef e (update z j ξ) l) (z l) := by rw [IsPolyLtPred, update_of_ne c]

theorem complex_analytic_eq_of_sum_lem (g : ℂ → ℂ) (ξ : ℂ) : (fwdDiff 1)^[3] g ξ = ∑ k : Fin 4, (![-1, 3, -3, 1] : Fin 4 → ℂ) k * g (ξ + (k : ℕ)) := by
  simp [fwdDiff, Fin.sum_univ_four, add_assoc]; ring_nf
def AbelianHeightsNs490 (S : Finset (Fin a)) : Set (V a) :=
  {z | ∀ l, (-(1 / 2) < (z l).im ∧ |(z l).re| ≤ 5) ∧ (l ∈ S → -(1 / 4) < (z l).im ∧ |(z l).re| < 1)}
def wt (K : ℕ) (S : Finset (Fin a)) (z : V a) : ℝ := Real.exp (2 * π * K * ∑ l ∈ Sᶜ, (z l).im)
theorem abs_le_lem_168 (h : z ∈ AbelianHeightsNs490 S) : z ∈ U a := fun l => lt_trans (by norm_num) (h l).1.1
theorem complex_analytic_mem_of_abs_lem {S' : Finset (Fin a)} (h : z ∈ AbelianHeightsNs490 S) (u : S' ⊆ S) (x : -(1 / 2) < ξ.im) (y : |ξ.re| ≤ 5) (w : j ∈ S' → -(1 / 4) < ξ.im ∧ |ξ.re| < 1) :
    update z j ξ ∈ AbelianHeightsNs490 S' := fun l => by
  by_cases c : l = j
  · subst c; rw [update_self]; exact ⟨⟨x, y⟩, w⟩
  · rw [update_of_ne c]; exact ⟨(h l).1, fun t => (h l).2 (u t)⟩
theorem exp_eq_lem_112 (c : l ∉ S) : wt K S (update z l ξ) = wt K (insert l S) z * Real.exp (2 * π * K * ξ.im) := by
  rw [wt, wt, ← Real.exp_add, ← mul_add, compl_insert, ← sum_erase_add _ _ (mem_compl.2 c), update_self]
  congr 3
  exact sum_congr rfl fun t x => by rw [update_of_ne (ne_of_mem_erase x)]
structure MatrixLinearNs92 (K : ℕ) (S : Finset (Fin a)) (C : ℝ) (e : V a → ℂ) : Prop where
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ e (U a)
  abelian_heights_lt_lem_46 : ∀ j ∉ S, ∀ z ∈ U a, ∀ ξ : ℂ, -(3 / 4) < ξ.im → (fwdDiff 1)^[3] (idealIdealDef e z j) ξ = 0
  IsMvpolyPolyCardExistsPred10 : ∀ z ∈ AbelianHeightsNs490 S, ‖e z‖ ≤ C * wt K S z
  IsSumZmodLePred8 : ∀ j ∈ S, ∀ z ∈ AbelianHeightsNs490 S, ∀ ξ : ℂ, (z j).im ≤ ξ.im → |ξ.re| < 1 →
    ‖e (update z j ξ) - e z‖ ≤ C * wt K S z * Real.exp (-π * (z j).im) * ‖ξ - z j‖
theorem MatrixLinearNs92.congr (h : MatrixLinearNs92 K S C e) {e' : V a → ℂ} (u : ∀ z ∈ U a, e z = e' z) : MatrixLinearNs92 K S C e' where
  matrix_linear_eq_lem_6810 := h.matrix_linear_eq_lem_6810.congr complex_analytic_le_lem_4 u
  abelian_heights_lt_lem_46 j x z c ξ y := by
    rw [← h.abelian_heights_lt_lem_46 j x z c ξ y, complex_analytic_eq_of_sum_lem, complex_analytic_eq_of_sum_lem]
    exact sum_congr rfl fun k _ => by rw [idealIdealDef, idealIdealDef, u _ (complex_analytic_eventually_lem_36 c j (by simpa using y))]
  IsMvpolyPolyCardExistsPred10 z c := u z (abs_le_lem_168 c) ▸ h.IsMvpolyPolyCardExistsPred10 z c
  IsSumZmodLePred8 j x z c ξ y w := by rw [← u z (abs_le_lem_168 c), ← u _ (complex_analytic_eventually_lem_36 (abs_le_lem_168 c) j ((abs_le_lem_168 c j).trans_le y))]; exact h.IsSumZmodLePred8 j x z c ξ y w
def One (K N : ℕ) (p : ℕ → Polynomial ℂ) (κ : ℝ) : Prop := ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
  (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[3] g z = 0) →
  (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ 5 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
  ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖sumPolyDef N p g z‖ ≤ κ * B ∧ ‖deriv (sumPolyDef N p g) z‖ ≤ κ * B * Real.exp (-π * z.im)
theorem complex_analytic_lt_lem_12 (x : -(1 / 2) < ξ.im) : -(3 / 4) < ξ.im := lt_trans (by norm_num) x
theorem MatrixLinearNs92.matrix_linear_eq_lem_192 (o : One K N p κ) (h : MatrixLinearNs92 K S C e) (c : l ∉ S) : MatrixLinearNs92 K (insert l S) (κ * C) (IsPolyLtPred N p l e) := by
  have key : ∀ z ∈ AbelianHeightsNs490 (insert l S), _ := fun z x => o (idealIdealDef e z l) (C * wt K (insert l S) z) (fun _ y => analytic_has_deriv_lt_lem h.matrix_linear_eq_lem_6810 (abs_le_lem_168 x) l (complex_analytic_lt_lem_12 y))
    (fun _ y => h.abelian_heights_lt_lem_46 l c z (abs_le_lem_168 x) _ (complex_analytic_lt_lem_12 y)) fun ξ y w => by
      rw [mul_assoc, ← exp_eq_lem_112 c]; exact h.IsMvpolyPolyCardExistsPred10 _ (complex_analytic_mem_of_abs_lem x (subset_insert _ _) y w fun t => (c t).elim)
  have h_mem_hyp_550 : ∀ z ∈ AbelianHeightsNs490 (insert l S), _ := fun z x => (x l).2 (mem_insert_self l S)
  refine ⟨analytic_cont_eq_lem h.matrix_linear_eq_lem_6810, fun j x z u ξ y => ?_, fun z x => by rw [mul_assoc]; exact (key z x _ (h_mem_hyp_550 z x).1 (h_mem_hyp_550 z x).2).1, fun j x z u ξ y w => ?_⟩
  · have n : l ≠ j := fun t => x (t ▸ mem_insert_self _ _)
    rw [complex_analytic_eq_of_sum_lem]
    simp only [idealIdealDef, sum_eq_lem_2462 n]
    rw [← sum_mem_lem_1218 (g := fun _ => 0) univ _ (fun k _ => analytic_has_deriv_lt_lem h.matrix_linear_eq_lem_6810 (complex_analytic_eventually_lem_36 u j (by simpa using y)) l (u l)) ((sum_ne_zero_of_abs_lem (u l)).mono fun η t => by
      rw [← h.abelian_heights_lt_lem_46 j (fun t => x (mem_insert_of_mem t)) _ (complex_analytic_eventually_lem_36 u l t) ξ y, complex_analytic_eq_of_sum_lem]
      exact sum_congr rfl fun k _ => by rw [idealIdealDef, idealIdealDef, update_comm n])]
    simpa using sum_mem_lem_1218 (N := N) (p := p) (g := fun _ => 0) (ξ := z l) (∅ : Finset Unit) 0 (h := 0) (by simp) (by simp)
  by_cases n : l = j
  · subst n
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := idealIdealDef (IsPolyLtPred N p l e) z l) (C := κ * (C * wt K (insert l S) z) * Real.exp (-π * (z l).im))
      (s := {η : ℂ | (z l).im ≤ η.im} ∩ ({η : ℂ | -1 < η.re} ∩ {η : ℂ | η.re < 1})) (x := z l) (y := ξ)
      (fun η t => (analytic_has_deriv_lt_lem (analytic_cont_eq_lem h.matrix_linear_eq_lem_6810) (abs_le_lem_168 u) l ((abs_le_lem_168 u l).trans_le t.1)).differentiableAt) (fun η t => by
        obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key z u η ((h_mem_hyp_550 z u).1.trans_le t.1) (abs_lt.2 t.2)
        rw [complex_analytic_ne_lem_4]
        exact linear_recurrence_eq_lem_500.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show (z l).im ≤ η.im from t.1]))
          ((norm_nonneg _).trans linear_recurrence_eq_lem_486)))
      ((convex_halfSpace_im_ge _).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))) ⟨le_refl (z l).im, abs_lt.1 (h_mem_hyp_550 z u).2⟩ ⟨y, abs_lt.1 w⟩
    simpa only [idealIdealDef, update_eq_self, mul_assoc] using this
  have prodDef_92 : j ∈ S := (mem_insert.1 x).resolve_left (Ne.symm n)
  have v := complex_analytic_eventually_lem_36 (abs_le_lem_168 u) j ((abs_le_lem_168 u j).trans_le y)
  rw [sum_eq_lem_2462 n, IsPolyLtPred, ← complex_analytic_eq_lem_142 (analytic_has_deriv_lt_lem h.matrix_linear_eq_lem_6810 v l (abs_le_lem_168 u l)) (analytic_has_deriv_lt_lem h.matrix_linear_eq_lem_6810 (abs_le_lem_168 u) l (abs_le_lem_168 u l))]
  refine (o _ (C * wt K (insert l S) z * Real.exp (-π * (z j).im) * ‖ξ - z j‖) (fun _ t => (analytic_has_deriv_lt_lem h.matrix_linear_eq_lem_6810 v l (complex_analytic_lt_lem_12 t)).sub (analytic_has_deriv_lt_lem h.matrix_linear_eq_lem_6810 (abs_le_lem_168 u) l (complex_analytic_lt_lem_12 t)))
    (fun η t => ?_) (fun η t r => ?_) _ (h_mem_hyp_550 z u).1 (h_mem_hyp_550 z u).2).1.trans_eq (by ring)
  · have a1 := h.abelian_heights_lt_lem_46 l c _ v η (complex_analytic_lt_lem_12 t)
    have a2 := h.abelian_heights_lt_lem_46 l c _ (abs_le_lem_168 u) η (complex_analytic_lt_lem_12 t)
    rw [complex_analytic_eq_of_sum_lem] at a1 a2 ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, a1, a2, sub_zero]
  · have := h.IsSumZmodLePred8 j prodDef_92 _ (complex_analytic_mem_of_abs_lem u (subset_insert _ _) t r (j := l) fun t => (c t).elim) ξ (by rwa [update_of_ne (Ne.symm n)]) w
    rw [update_of_ne (Ne.symm n), exp_eq_lem_112 c, update_comm n] at this
    exact this.trans_eq (by ring)
theorem MatrixLinearNs92.fin (h : MatrixLinearNs92 K univ C e) (x : z ∈ MatrixLinearNs2108 a) : ‖e z‖ ≤ C ∧ ∀ j, ‖MatrixLinearNs1910 j e z‖ ≤ C * Real.exp (-π * (z j).im) := by
  have u : z ∈ AbelianHeightsNs490 univ := fun l => ⟨⟨lt_trans (by norm_num) (x l).2, (x l).1.le.trans (by norm_num)⟩, fun _ => (x l).symm⟩
  have w : wt K univ z = 1 := by simp [wt]
  have b : ‖e z‖ ≤ C := by simpa [w] using h.IsMvpolyPolyCardExistsPred10 z u
  refine ⟨b, fun j => ?_⟩
  have d : HasDerivAt (fun ξ => idealIdealDef e z j (z j + ξ)) (MatrixLinearNs1910 j e z) ((0 : ℝ) : ℂ) := by
    have := analytic_has_deriv_eq_lem h.matrix_linear_eq_lem_6810 (abs_le_lem_168 u) j (abs_le_lem_168 u j)
    rw [idealIdealDef, update_eq_self] at this
    exact HasDerivAt.comp_const_add _ _ (by rwa [ofReal_zero, add_zero])
  refine d.comp_ofReal.le_of_lip' (mul_nonneg ((norm_nonneg _).trans b) (Real.exp_pos _).le) ?_
  have : ∀ᶠ t : ℝ in 𝓝 0, |(z j).re + t| < 1 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using (x j).1)
  filter_upwards [this] with t r
  simpa [idealIdealDef, w] using h.IsSumZmodLePred8 j (mem_univ j) z u (z j + t) (by simp) (by simpa using r)

variable {f : V a → V m} {G : V a → matrixDef_346 n q} {v : Fin n → V a → ℂ}
def GeneralPosition (f : V a → V m) (G : V a → matrixDef_346 n q) (d : ℕ) (v : Fin n → V a → ℂ) : Prop :=
  ∃ A : Fin q → V a → ℂ, (∀ t, CoreArithmeticNs226 d (U a) f (A t)) ∧ ∀ i, ∀ z ∈ U a, v i z = ∑ t, G z i t * A t z
variable (g : ∀ i k, AnalyticOnNhd ℂ (G · i k) (U a)) (mvpoly_poly_eq_lem_1152 : PolynomialRingsNs1072 R (U a) f) (IsMatrixSumEqPred2 : WittSubspaceNs1120 R f G)
include g mvpoly_poly_eq_lem_1152
theorem GeneralPosition.matrix_linear_eq_lem_6810 (h : GeneralPosition f G d v) (i : Fin n) : AnalyticOnNhd ℂ (v i) (U a) := h.elim fun _ h =>
  AnalyticOnNhd.congr complex_analytic_le_lem_4 (fun z c => Finset.analyticAt_fun_sum _ fun t _ => (g i t z c).mul ((h.1 t).matrix_linear_eq_lem_6810 complex_analytic_le_lem_4 mvpoly_poly_eq_lem_1152.1 z c)) fun z c => (h.2 i z c).symm
include IsMatrixSumEqPred2
theorem GeneralPosition.sum_eq_lem_1946 (h : GeneralPosition f G d v) : GeneralPosition f G (d + R) fun i => MatrixLinearNs1910 j (v i) := by
  obtain ⟨A, s, u⟩ := h
  obtain ⟨Ω, o, w⟩ := IsMatrixSumEqPred2 j
  refine ⟨_, fun t => (CoreArithmeticNs226.core_arithmetic_prop_lem_8 univ fun k _ => (s k).mul (o t k)).add ((s t).deriv_sum_eq_of_coeff_lem complex_analytic_le_lem_4 mvpoly_poly_eq_lem_1152 j), fun i z c => ?_⟩
  show fderiv ℂ (v i) z (Pi.single j 1) = _
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (complex_analytic_le_lem_4.mem_nhds c) (u i)), (HasFDerivAt.fun_sum fun t _ =>
    (g i t z c).differentiableAt.hasFDerivAt.fun_mul ((s t).matrix_linear_eq_lem_6810 complex_analytic_le_lem_4 mvpoly_poly_eq_lem_1152.1 z c).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w z c, Matrix.mul_apply,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem GeneralPosition.complex_analytic_eq_of_nat_deg_lem (h : GeneralPosition f G d v) (dp : ∀ i, (p i).natDegree ≤ 3) (mvpoly_poly_mem_lem_158 : CoreArithmeticNs226 R (U a) f (· j)) : GeneralPosition f G (d + (N + 3) * R) fun i => IsPolyLtPred N p j (v i) := by
  have : ∀ k, GeneralPosition f G (d + k * R) fun i => (MatrixLinearNs1910 j)^[k] (v i) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k u => simpa only [iterate_succ_apply', add_mul, one_mul, add_assoc] using u.sum_eq_lem_1946 g mvpoly_poly_eq_lem_1152 IsMatrixSumEqPred2 (j := j)
  choose A s u using this
  refine ⟨_, fun t => CoreArithmeticNs226.core_arithmetic_prop_lem_8 (range N) fun k x => ((mvpoly_poly_mem_lem_158.witt_subspace_eq_of_mvpoly_poly_lem (dp k)).mul (s k t)).mono (by nlinarith [mem_range.1 x]), fun i z c => ?_⟩
  simp only [analytic_sum_mem_lem (h.matrix_linear_eq_lem_6810 g mvpoly_poly_eq_lem_1152 i) c, u _ i z c, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem ideal_exists_of_prime_lem (o : One K N p κ) (dp : ∀ i, (p i).natDegree ≤ 3) (core_arithmetic_eq_lem_16174 : ∀ u : Polynomial ℂ, u.natDegree < 3 → ∀ ξ, sumPolyDef N p u.eval ξ = u.eval 0)
    (mvpoly_poly_mem_lem_158 : ∀ j, CoreArithmeticNs226 R (U a) f (· j)) (h : GeneralPosition f G d v) {θ : Fin n → V a → ℂ} (t : ∀ i z j, ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ idealIdealDef (θ i) z j = u.eval)
    (b : ∀ i, MatrixLinearNs92 K ∅ C fun z => v i z - θ i z) (S : Finset (Fin a)) :
    ∃ v, GeneralPosition f G (d + S.card * ((N + 3) * R)) v ∧ ∀ i, MatrixLinearNs92 K S (κ ^ S.card * C) fun z => v i z - θ i (S.piecewise 0 z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using h, by simpa using b⟩
  | insert l S c u =>
    obtain ⟨v, h, b⟩ := u
    rw [card_insert_of_notMem c, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    refine ⟨_, h.complex_analytic_eq_of_nat_deg_lem g mvpoly_poly_eq_lem_1152 IsMatrixSumEqPred2 dp (mvpoly_poly_mem_lem_158 l), fun i => ((b i).matrix_linear_eq_lem_192 o c).congr fun z x => ?_⟩
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := t i (S.piecewise 0 z) l
    have : idealIdealDef (fun z => v i z - θ i (S.piecewise 0 z)) z l = idealIdealDef (v i) z l - u.eval := funext fun ξ => by
      rw [← core_arithmetic_eq_lem_20322]; simp only [idealIdealDef, Pi.sub_apply, update_piecewise_of_notMem _ _ _ c]
    rw [IsPolyLtPred, this, complex_analytic_eq_lem_142 (h := u.eval) (analytic_has_deriv_lt_lem (h.matrix_linear_eq_lem_6810 g mvpoly_poly_eq_lem_1152 i) x l (x l)) (analyticAt_id.aeval_polynomial u), core_arithmetic_eq_lem_16174 u u1, piecewise_insert, ← congrFun core_arithmetic_eq_lem_20322 0]
    rfl

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs2372
