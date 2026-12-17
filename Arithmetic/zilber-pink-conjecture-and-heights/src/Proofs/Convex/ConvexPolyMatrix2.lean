import Proofs.MvPolynomial.MvpolyPolyMatrix181

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_4729.AuxNs475.aux_sym_8252
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n q m N K d R : ℕ} {p : ℕ → Polynomial ℂ} {ι : Type} {e : V a → ℂ} {z : V a} {j l : Fin a} {S : Finset (Fin a)} {C κ : ℝ} {ξ : ℂ}

abbrev U (a : ℕ) := aux_sym_2849 (3 / 4) a
def aux_sym_120 (e : V a → ℂ) (z : V a) (j : Fin a) (ξ : ℂ) : ℂ := e (update z j ξ)
def aux_sym_7535 (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := fderiv ℂ e z (Pi.single j 1)
def aux_sym_3394 (N : ℕ) (p : ℕ → Polynomial ℂ) (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := polyComplexDerivDef_3 N p (aux_sym_120 e z j) (z j)
theorem aux_sym_8579 (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : update z j ξ ∈ U a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using x, by simpa [c] using h l]
theorem aux_sym_3679 (x : -(3 / 4) < ξ.im) : ∀ᶠ η in 𝓝 ξ, -(3 / 4) < η.im := (isOpen_lt continuous_const continuous_im).mem_nhds x
theorem complex_analytic_lem_53 (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : AnalyticAt ℂ (aux_sym_120 e z j) ξ :=
  (o _ (aux_sym_8579 h j x)).comp (complex_analytic_lem_138 z j ξ)
theorem deriv_of_complex_lem_26 (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : HasDerivAt (aux_sym_120 e z j) (aux_sym_120 (aux_sym_7535 j e) z j ξ) ξ :=
  (o _ (aux_sym_8579 h j x)).differentiableAt.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update z j ξ)
theorem complex_lem_158 (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (aux_sym_7535 j e) (U a) := fun z h =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V a)).analyticAt _).comp (o z h).fderiv
theorem deriv_eq_of_complex_lem_19 (i : ℕ) (o : AnalyticOnNhd ℂ e (U a)) :
    AnalyticOnNhd ℂ ((aux_sym_7535 j)^[i] e) (U a) ∧ ∀ z ∈ U a, iteratedDeriv i (aux_sym_120 e z j) (z j) = (aux_sym_7535 j)^[i] e z := by
  induction i generalizing e with
  | zero => exact ⟨o, fun z _ => by simp [aux_sym_120]⟩
  | succ i h =>
    refine ⟨(h (complex_lem_158 o)).1, fun z c => ?_⟩
    rw [iteratedDeriv_succ', iterate_succ_apply, ← (h (complex_lem_158 o)).2 z c]
    exact EventuallyEq.iteratedDeriv_eq i ((aux_sym_3679 (c j)).mono fun η x => (deriv_of_complex_lem_26 o c j x).deriv)
theorem eval_sum_eq_of_complex_lem_5 (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) : aux_sym_3394 N p j e z = ∑ i ∈ range N, (p i).eval (z j) * (aux_sym_7535 j)^[i] e z := by
  unfold aux_sym_3394 polyComplexDerivDef_3; exact sum_congr rfl fun i _ => by rw [(deriv_eq_of_complex_lem_19 i o).2 z h]
theorem complex_lem_166 (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (aux_sym_3394 N p j e) (U a) :=
  AnalyticOnNhd.congr aux_lem_4326 (fun z h => Finset.analyticAt_fun_sum _ fun i _ =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z).aeval_polynomial (p i)).mul ((deriv_eq_of_complex_lem_19 i o).1 z h)) fun z h => (eval_sum_eq_of_complex_lem_5 o h).symm
theorem sum_eq_of_complex_analytic_lem (s : Finset ι) (c : ι → ℂ) {g : ℂ → ℂ} {h : ι → ℂ → ℂ} (o : ∀ t ∈ s, AnalyticAt ℂ (h t) ξ)
    (u : ∀ᶠ η in 𝓝 ξ, g η = ∑ t ∈ s, c t * h t η) : polyComplexDerivDef_3 N p g ξ = ∑ t ∈ s, c t * polyComplexDerivDef_3 N p (h t) ξ := by
  simp only [polyComplexDerivDef_3, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EventuallyEq.iteratedDeriv_eq i u, iteratedDeriv_fun_sum fun t x => (analyticAt_const.fun_mul (o t x)).contDiffAt, mul_sum]
  exact sum_congr rfl fun t _ => by rw [iteratedDeriv_const_mul_field]; ring
theorem eq_of_complex_analytic_lem_3 {g h : ℂ → ℂ} (o : AnalyticAt ℂ g ξ) (o' : AnalyticAt ℂ h ξ) : polyComplexDerivDef_3 N p (g - h) ξ = polyComplexDerivDef_3 N p g ξ - polyComplexDerivDef_3 N p h ξ := by
  simp only [polyComplexDerivDef_3, ← sum_sub_distrib, ← mul_sub, iteratedDeriv_sub o.contDiffAt o'.contDiffAt]
theorem aux_eq_lem_8000 : aux_sym_120 (aux_sym_3394 N p j e) z j = polyComplexDerivDef_3 N p (aux_sym_120 e z j) := funext fun ξ => by
  unfold aux_sym_120 aux_sym_3394 aux_sym_120; simp only [update_idem, update_self]
theorem aux_eq_lem_15554 (c : l ≠ j) : aux_sym_3394 N p l e (update z j ξ) = polyComplexDerivDef_3 N p (aux_sym_120 e (update z j ξ) l) (z l) := by rw [aux_sym_3394, update_of_ne c]

theorem complex_sum_eq_lem_33 (g : ℂ → ℂ) (ξ : ℂ) : (fwdDiff 1)^[3] g ξ = ∑ k : Fin 4, (![-1, 3, -3, 1] : Fin 4 → ℂ) k * g (ξ + (k : ℕ)) := by
  simp [fwdDiff, Fin.sum_univ_four, add_assoc]; ring_nf
def aux_sym_9049 (S : Finset (Fin a)) : Set (V a) :=
  {z | ∀ l, (-(1 / 2) < (z l).im ∧ |(z l).re| ≤ 5) ∧ (l ∈ S → -(1 / 4) < (z l).im ∧ |(z l).re| < 1)}
def wt (K : ℕ) (S : Finset (Fin a)) (z : V a) : ℝ := Real.exp (2 * π * K * ∑ l ∈ Sᶜ, (z l).im)
theorem aux_mem_lem_193 (h : z ∈ aux_sym_9049 S) : z ∈ U a := fun l => lt_trans (by norm_num) (h l).1.1
theorem mem_of_finset_lem_60 {S' : Finset (Fin a)} (h : z ∈ aux_sym_9049 S) (u : S' ⊆ S) (x : -(1 / 2) < ξ.im) (y : |ξ.re| ≤ 5) (w : j ∈ S' → -(1 / 4) < ξ.im ∧ |ξ.re| < 1) :
    update z j ξ ∈ aux_sym_9049 S' := fun l => by
  by_cases c : l = j
  · subst c; rw [update_self]; exact ⟨⟨x, y⟩, w⟩
  · rw [update_of_ne c]; exact ⟨(h l).1, fun t => (h l).2 (u t)⟩
theorem exp_eq_lem_89 (c : l ∉ S) : wt K S (update z l ξ) = wt K (insert l S) z * Real.exp (2 * π * K * ξ.im) := by
  rw [wt, wt, ← Real.exp_add, ← mul_add, compl_insert, ← sum_erase_add _ _ (mem_compl.2 c), update_self]
  congr 3
  exact sum_congr rfl fun t x => by rw [update_of_ne (ne_of_mem_erase x)]
structure AuxNs262 (K : ℕ) (S : Finset (Fin a)) (C : ℝ) (e : V a → ℂ) : Prop where
  aux_sym_5420 : AnalyticOnNhd ℂ e (U a)
  aux_sym_3635 : ∀ j ∉ S, ∀ z ∈ U a, ∀ ξ : ℂ, -(3 / 4) < ξ.im → (fwdDiff 1)^[3] (aux_sym_120 e z j) ξ = 0
  aux_sym_2926 : ∀ z ∈ aux_sym_9049 S, ‖e z‖ ≤ C * wt K S z
  aux_sym_10973 : ∀ j ∈ S, ∀ z ∈ aux_sym_9049 S, ∀ ξ : ℂ, (z j).im ≤ ξ.im → |ξ.re| < 1 →
    ‖e (update z j ξ) - e z‖ ≤ C * wt K S z * Real.exp (-π * (z j).im) * ‖ξ - z j‖
theorem AuxNs262.congr (h : AuxNs262 K S C e) {e' : V a → ℂ} (u : ∀ z ∈ U a, e z = e' z) : AuxNs262 K S C e' where
  aux_sym_5420 := h.aux_sym_5420.congr aux_lem_4326 u
  aux_sym_3635 j x z c ξ y := by
    rw [← h.aux_sym_3635 j x z c ξ y, complex_sum_eq_lem_33, complex_sum_eq_lem_33]
    exact sum_congr rfl fun k _ => by rw [aux_sym_120, aux_sym_120, u _ (aux_sym_8579 c j (by simpa using y))]
  aux_sym_2926 z c := u z (aux_mem_lem_193 c) ▸ h.aux_sym_2926 z c
  aux_sym_10973 j x z c ξ y w := by rw [← u z (aux_mem_lem_193 c), ← u _ (aux_sym_8579 (aux_mem_lem_193 c) j ((aux_mem_lem_193 c j).trans_le y))]; exact h.aux_sym_10973 j x z c ξ y w
def One (K N : ℕ) (p : ℕ → Polynomial ℂ) (κ : ℝ) : Prop := ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
  (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[3] g z = 0) →
  (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ 5 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
  ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖polyComplexDerivDef_3 N p g z‖ ≤ κ * B ∧ ‖deriv (polyComplexDerivDef_3 N p g) z‖ ≤ κ * B * Real.exp (-π * z.im)
theorem aux_sym_4030 (x : -(1 / 2) < ξ.im) : -(3 / 4) < ξ.im := lt_trans (by norm_num) x
theorem AuxNs262.aux_sym_302 (o : One K N p κ) (h : AuxNs262 K S C e) (c : l ∉ S) : AuxNs262 K (insert l S) (κ * C) (aux_sym_3394 N p l e) := by
  have key : ∀ z ∈ aux_sym_9049 (insert l S), _ := fun z x => o (aux_sym_120 e z l) (C * wt K (insert l S) z) (fun _ y => complex_analytic_lem_53 h.aux_sym_5420 (aux_mem_lem_193 x) l (aux_sym_4030 y))
    (fun _ y => h.aux_sym_3635 l c z (aux_mem_lem_193 x) _ (aux_sym_4030 y)) fun ξ y w => by
      rw [mul_assoc, ← exp_eq_lem_89 c]; exact h.aux_sym_2926 _ (mem_of_finset_lem_60 x (subset_insert _ _) y w fun t => (c t).elim)
  have h_step_6753 : ∀ z ∈ aux_sym_9049 (insert l S), _ := fun z x => (x l).2 (mem_insert_self l S)
  refine ⟨complex_lem_166 h.aux_sym_5420, fun j x z u ξ y => ?_, fun z x => by rw [mul_assoc]; exact (key z x _ (h_step_6753 z x).1 (h_step_6753 z x).2).1, fun j x z u ξ y w => ?_⟩
  · have n : l ≠ j := fun t => x (t ▸ mem_insert_self _ _)
    rw [complex_sum_eq_lem_33]
    simp only [aux_sym_120, aux_eq_lem_15554 n]
    rw [← sum_eq_of_complex_analytic_lem (g := fun _ => 0) univ _ (fun k _ => complex_analytic_lem_53 h.aux_sym_5420 (aux_sym_8579 u j (by simpa using y)) l (u l)) ((aux_sym_3679 (u l)).mono fun η t => by
      rw [← h.aux_sym_3635 j (fun t => x (mem_insert_of_mem t)) _ (aux_sym_8579 u l t) ξ y, complex_sum_eq_lem_33]
      exact sum_congr rfl fun k _ => by rw [aux_sym_120, aux_sym_120, update_comm n])]
    simpa using sum_eq_of_complex_analytic_lem (N := N) (p := p) (g := fun _ => 0) (ξ := z l) (∅ : Finset Unit) 0 (h := 0) (by simp) (by simp)
  by_cases n : l = j
  · subst n
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := aux_sym_120 (aux_sym_3394 N p l e) z l) (C := κ * (C * wt K (insert l S) z) * Real.exp (-π * (z l).im))
      (s := {η : ℂ | (z l).im ≤ η.im} ∩ ({η : ℂ | -1 < η.re} ∩ {η : ℂ | η.re < 1})) (x := z l) (y := ξ)
      (fun η t => (complex_analytic_lem_53 (complex_lem_166 h.aux_sym_5420) (aux_mem_lem_193 u) l ((aux_mem_lem_193 u l).trans_le t.1)).differentiableAt) (fun η t => by
        obtain ⟨aux_sym_5336, aux_sym_5555⟩ := key z u η ((h_step_6753 z u).1.trans_le t.1) (abs_lt.2 t.2)
        rw [aux_eq_lem_8000]
        exact aux_sym_5555.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show (z l).im ≤ η.im from t.1]))
          ((norm_nonneg _).trans aux_sym_5336)))
      ((convex_halfSpace_im_ge _).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))) ⟨le_refl (z l).im, abs_lt.1 (h_step_6753 z u).2⟩ ⟨y, abs_lt.1 w⟩
    simpa only [aux_sym_120, update_eq_self, mul_assoc] using this
  have aux_sym_6248 : j ∈ S := (mem_insert.1 x).resolve_left (Ne.symm n)
  have v := aux_sym_8579 (aux_mem_lem_193 u) j ((aux_mem_lem_193 u j).trans_le y)
  rw [aux_eq_lem_15554 n, aux_sym_3394, ← eq_of_complex_analytic_lem_3 (complex_analytic_lem_53 h.aux_sym_5420 v l (aux_mem_lem_193 u l)) (complex_analytic_lem_53 h.aux_sym_5420 (aux_mem_lem_193 u) l (aux_mem_lem_193 u l))]
  refine (o _ (C * wt K (insert l S) z * Real.exp (-π * (z j).im) * ‖ξ - z j‖) (fun _ t => (complex_analytic_lem_53 h.aux_sym_5420 v l (aux_sym_4030 t)).sub (complex_analytic_lem_53 h.aux_sym_5420 (aux_mem_lem_193 u) l (aux_sym_4030 t)))
    (fun η t => ?_) (fun η t r => ?_) _ (h_step_6753 z u).1 (h_step_6753 z u).2).1.trans_eq (by ring)
  · have a1 := h.aux_sym_3635 l c _ v η (aux_sym_4030 t)
    have a2 := h.aux_sym_3635 l c _ (aux_mem_lem_193 u) η (aux_sym_4030 t)
    rw [complex_sum_eq_lem_33] at a1 a2 ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, a1, a2, sub_zero]
  · have := h.aux_sym_10973 j aux_sym_6248 _ (mem_of_finset_lem_60 u (subset_insert _ _) t r (j := l) fun t => (c t).elim) ξ (by rwa [update_of_ne (Ne.symm n)]) w
    rw [update_of_ne (Ne.symm n), exp_eq_lem_89 c, update_comm n] at this
    exact this.trans_eq (by ring)
theorem AuxNs262.fin (h : AuxNs262 K univ C e) (x : z ∈ aux_sym_8115 a) : ‖e z‖ ≤ C ∧ ∀ j, ‖aux_sym_7535 j e z‖ ≤ C * Real.exp (-π * (z j).im) := by
  have u : z ∈ aux_sym_9049 univ := fun l => ⟨⟨lt_trans (by norm_num) (x l).2, (x l).1.le.trans (by norm_num)⟩, fun _ => (x l).symm⟩
  have w : wt K univ z = 1 := by simp [wt]
  have b : ‖e z‖ ≤ C := by simpa [w] using h.aux_sym_2926 z u
  refine ⟨b, fun j => ?_⟩
  have d : HasDerivAt (fun ξ => aux_sym_120 e z j (z j + ξ)) (aux_sym_7535 j e z) ((0 : ℝ) : ℂ) := by
    have := deriv_of_complex_lem_26 h.aux_sym_5420 (aux_mem_lem_193 u) j (aux_mem_lem_193 u j)
    rw [aux_sym_120, update_eq_self] at this
    exact HasDerivAt.comp_const_add _ _ (by rwa [ofReal_zero, add_zero])
  refine d.comp_ofReal.le_of_lip' (mul_nonneg ((norm_nonneg _).trans b) (Real.exp_pos _).le) ?_
  have : ∀ᶠ t : ℝ in 𝓝 0, |(z j).re + t| < 1 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using (x j).1)
  filter_upwards [this] with t r
  simpa [aux_sym_120, w] using h.aux_sym_10973 j (mem_univ j) z u (z j + t) (by simp) (by simpa using r)

variable {f : V a → V m} {G : V a → aux_sym_3528 n q} {v : Fin n → V a → ℂ}
def AuxStruct27 (f : V a → V m) (G : V a → aux_sym_3528 n q) (d : ℕ) (v : Fin n → V a → ℂ) : Prop :=
  ∃ A : Fin q → V a → ℂ, (∀ t, aux_sym_360 d (U a) f (A t)) ∧ ∀ i, ∀ z ∈ U a, v i z = ∑ t, G z i t * A t z
variable (g : ∀ i k, AnalyticOnNhd ℂ (G · i k) (U a)) (aux_sym_4826 : aux_sym_4937 R (U a) f) (aux_sym_4960 : aux_sym_10109 R f G)
include g aux_sym_4826
theorem AuxStruct27.aux_sym_5420 (h : AuxStruct27 f G d v) (i : Fin n) : AnalyticOnNhd ℂ (v i) (U a) := h.elim fun _ h =>
  AnalyticOnNhd.congr aux_lem_4326 (fun z c => Finset.analyticAt_fun_sum _ fun t _ => (g i t z c).mul ((h.1 t).aux_sym_5420 aux_lem_4326 aux_sym_4826.1 z c)) fun z c => (h.2 i z c).symm
include aux_sym_4960
theorem AuxStruct27.aux_sym_8253 (h : AuxStruct27 f G d v) : AuxStruct27 f G (d + R) fun i => aux_sym_7535 j (v i) := by
  obtain ⟨A, s, u⟩ := h
  obtain ⟨Ω, o, w⟩ := aux_sym_4960 j
  refine ⟨_, fun t => (aux_sym_360.aux_sym_39 univ fun k _ => (s k).mul (o t k)).add ((s t).aux_sym_1508 aux_lem_4326 aux_sym_4826 j), fun i z c => ?_⟩
  show fderiv ℂ (v i) z (Pi.single j 1) = _
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (aux_lem_4326.mem_nhds c) (u i)), (HasFDerivAt.fun_sum fun t _ =>
    (g i t z c).differentiableAt.hasFDerivAt.fun_mul ((s t).aux_sym_5420 aux_lem_4326 aux_sym_4826.1 z c).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w z c, Matrix.mul_apply,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem AuxStruct27.aux_sym_2324 (h : AuxStruct27 f G d v) (dp : ∀ i, (p i).natDegree ≤ 3) (aux_sym_5621 : aux_sym_360 R (U a) f (· j)) : AuxStruct27 f G (d + (N + 3) * R) fun i => aux_sym_3394 N p j (v i) := by
  have : ∀ k, AuxStruct27 f G (d + k * R) fun i => (aux_sym_7535 j)^[k] (v i) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k u => simpa only [iterate_succ_apply', add_mul, one_mul, add_assoc] using u.aux_sym_8253 g aux_sym_4826 aux_sym_4960 (j := j)
  choose A s u using this
  refine ⟨_, fun t => aux_sym_360.aux_sym_39 (range N) fun k x => ((aux_sym_5621.aux_decl_80 (dp k)).mul (s k t)).mono (by nlinarith [mem_range.1 x]), fun i z c => ?_⟩
  simp only [eval_sum_eq_of_complex_lem_5 (h.aux_sym_5420 g aux_sym_4826 i) c, u _ i z c, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem aux_decl_21 (o : One K N p κ) (dp : ∀ i, (p i).natDegree ≤ 3) (aux_sym_6979 : ∀ u : Polynomial ℂ, u.natDegree < 3 → ∀ ξ, polyComplexDerivDef_3 N p u.eval ξ = u.eval 0)
    (aux_sym_5621 : ∀ j, aux_sym_360 R (U a) f (· j)) (h : AuxStruct27 f G d v) {θ : Fin n → V a → ℂ} (t : ∀ i z j, ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ aux_sym_120 (θ i) z j = u.eval)
    (b : ∀ i, AuxNs262 K ∅ C fun z => v i z - θ i z) (S : Finset (Fin a)) :
    ∃ v, AuxStruct27 f G (d + S.card * ((N + 3) * R)) v ∧ ∀ i, AuxNs262 K S (κ ^ S.card * C) fun z => v i z - θ i (S.piecewise 0 z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using h, by simpa using b⟩
  | insert l S c u =>
    obtain ⟨v, h, b⟩ := u
    rw [card_insert_of_notMem c, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    refine ⟨_, h.aux_sym_2324 g aux_sym_4826 aux_sym_4960 dp (aux_sym_5621 l), fun i => ((b i).aux_sym_302 o c).congr fun z x => ?_⟩
    obtain ⟨u, u1, aux_sym_8753⟩ := t i (S.piecewise 0 z) l
    have : aux_sym_120 (fun z => v i z - θ i (S.piecewise 0 z)) z l = aux_sym_120 (v i) z l - u.eval := funext fun ξ => by
      rw [← aux_sym_8753]; simp only [aux_sym_120, Pi.sub_apply, update_piecewise_of_notMem _ _ _ c]
    rw [aux_sym_3394, this, eq_of_complex_analytic_lem_3 (h := u.eval) (complex_analytic_lem_53 (h.aux_sym_5420 g aux_sym_4826 i) x l (x l)) (analyticAt_id.aeval_polynomial u), aux_sym_6979 u u1, piecewise_insert, ← congrFun aux_sym_8753 0]
    rfl

end aux_sym_4729.AuxNs475.aux_sym_8252
