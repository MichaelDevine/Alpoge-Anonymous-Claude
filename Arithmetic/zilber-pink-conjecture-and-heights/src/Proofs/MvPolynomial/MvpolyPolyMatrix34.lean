import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

section h_step_16777

variable {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
  {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)} {g' : ℕ}

private def complexDef_131 (X : AuxStruct325 S Γ g') (φ : complexDef_360 g' → ℝ) (w : d → ℂ) : Set ℝ :=
  {x | ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = x}

private def complexDef_346 (X : AuxStruct325 S Γ g') (φ : complexDef_360 g' → ℝ) (w : d → ℂ) : ℝ :=
  sSup (complexDef_131 X φ w)

omit [Fintype d] [Fintype e] in
private theorem aux_eq_lem_6633 (X : AuxStruct325 S Γ g') {φ : complexDef_360 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v)
    {γ : aux_sym_5458 g} (hγ : γ ∈ Γ) {p : aux_sym_953 g d e} (hp : p ∈ S) :
    φ (X.pr (auxDef_2809 γ p.2.1)) = φ (X.pr p.2.1) := by
  have h1 : X.pr (auxDef_2809 γ p.2.1) = auxDef_2809 (X.π ⟨γ, hγ⟩) (X.pr p.2.1) := X.aux_sym_2144 ⟨γ, hγ⟩ p hp
  rw [h1]
  exact hφ _ _ (X.aux_sym_5420 p hp).2

private theorem complex_dist_eq_of_mvpoly_lem_3 (hS : MvpolySubgroupComplexStruct6 h S Γ) (X : AuxStruct325 S Γ g') {φ : complexDef_360 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v)
    {aux_sym_6643 : d → ℂ} (hw0 : MvPolynomial.eval aux_sym_6643 h ≠ 0) :
    ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → AuxNs473 g e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball aux_sym_6643 r) ∧ ∀ w ∈ ball aux_sym_6643 r, (w, σ w) ∈ S) ∧
      ∀ w ∈ ball aux_sym_6643 r, complexDef_131 X φ w = (fun σ => φ (X.pr (σ w).1)) '' 𝓑 := by
  obtain ⟨r, hr, 𝓑, hfin, hB, hcov⟩ := hS.loc aux_sym_6643 hw0
  refine ⟨r, hr, 𝓑, hfin, hB, fun w hw => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, hq'⟩ := hcov (w, q) hq hw
    refine ⟨σ, hσ, ?_⟩
    have hq'' : q = aux_sym_5466 γ (σ w) := hq'
    rw [hq'']
    exact (aux_eq_lem_6633 X hφ hγ (p := (w, σ w)) ((hB σ hσ).2 w hw)).symm
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ w, (hB σ hσ).2 w hw, rfl⟩

private theorem le_of_mvpoly_complex_lem_6 (aux_sym_3181 : auxDef_1825) (hS : MvpolySubgroupComplexStruct6 h S Γ) (aux_sym_8036 : S.Nonempty) (X : AuxStruct325 S Γ g')
    {φ : complexDef_360 g' → ℝ} (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) :
    complexDef_346 X φ w ∈ complexDef_131 X φ w ∧ ∀ x ∈ complexDef_131 X φ w, x ≤ complexDef_346 X φ w := by
  obtain ⟨r, hr, 𝓑, hfin, -, aux_sym_1515⟩ := complex_dist_eq_of_mvpoly_lem_3 hS X hφ hw
  have h_step_13981 : (complexDef_131 X φ w).Finite := by
    rw [aux_sym_1515 w (mem_ball_self hr)]
    exact hfin.image _
  obtain ⟨q, hq⟩ := aux_sym_3181 g d e h S Γ hS aux_sym_8036 w hw
  have h_step_24896 : (complexDef_131 X φ w).Nonempty := ⟨_, q, hq, rfl⟩
  exact ⟨h_step_24896.csSup_mem h_step_13981, fun x hx => le_csSup h_step_13981.bddAbove hx⟩

omit [Fintype d] in
private theorem mvpoly_complex_iff_lem_3 {w : d → ℂ} (w' : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ Z : Finset ℂ, ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0 := by
  classical
  have key : ∀ (t : ℂ) (p : MvPolynomial d ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i))
        p).eval t = MvPolynomial.eval (w + t • (w' - w)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp_all
    | mul_X p i hp => simp_all
  obtain ⟨P, h_step_45036⟩ : ∃ P : Polynomial ℂ, P =
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i)) h :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    intro hP
    have h0 : P.eval 0 = MvPolynomial.eval w h := by
      rw [h_step_45036, key, zero_smul, add_zero]
    rw [hP, Polynomial.eval_zero] at h0
    exact hw h0.symm
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, h_step_45036, key]

private theorem complex_lem_67 (aux_sym_3181 : auxDef_1825) (hS : MvpolySubgroupComplexStruct6 h S Γ) (aux_sym_8036 : S.Nonempty) (X : AuxStruct325 S Γ g')
    {φ : complexDef_360 g' → ℝ} (h_step_51029 : aux_decl_1008 φ) (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v)
    (w w' : d → ℂ) {t0 : ℂ} (aux_sym_9449 : MvPolynomial.eval (w + t0 • (w' - w)) h ≠ 0) :
    ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ aux_sym_2369 f t ∧
        f t ≤ complexDef_346 X φ (w + t • (w' - w))) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = complexDef_346 X φ (w + t • (w' - w)) := by
  set v := w' - w with aux_sym_6589
  obtain ⟨r', hr', 𝓑, hfin, hB, hV⟩ := complex_dist_eq_of_mvpoly_lem_3 hS X hφ aux_sym_9449
  have hpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hball : ∀ t ∈ ball t0 (r' / (‖v‖ + 1)), w + t • v ∈ ball (w + t0 • v) r' := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [lt_div_iff₀ hpos] at ht
    have : w + t • v - (w + t0 • v) = (t - t0) • v := by rw [sub_smul]; abel
    rw [this, norm_smul]
    nlinarith [norm_nonneg (t - t0), norm_nonneg v]
  refine ⟨r' / (‖v‖ + 1), div_pos hr' hpos,
    (fun σ t => φ (X.pr (σ (w + t • v)).1)) '' 𝓑, hfin.image _, ?_, ?_⟩
  · rintro f ⟨σ, hσ, rfl⟩ t ht
    have h_step_50922 : (w + t • v, σ (w + t • v)) ∈ S := (hB σ hσ).2 _ (hball t ht)
    have hpr := X.aux_sym_5420 _ h_step_50922
    have h_step_39849 : AnalyticAt ℂ (fun s : ℂ => w + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h_step_35766 : AnalyticAt ℂ σ (w + t • v) := (hB σ hσ).1 _ (hball t ht)
    have hτ : AnalyticAt ℂ (fun s : ℂ => X.pr (σ (w + s • v)).1) t :=
      AnalyticAt.comp (g := X.pr) (f := fun s : ℂ => (σ (w + s • v)).1) hpr.1
        (AnalyticAt.comp (g := Prod.fst) (f := fun s : ℂ => σ (w + s • v)) analyticAt_fst
          (AnalyticAt.comp (g := σ) (f := fun s : ℂ => w + s • v) h_step_35766 h_step_39849))
    refine ⟨?_, h_step_51029.sub _ t hτ hpr.2, ?_⟩
    · exact AnalyticAt.comp (g := φ) (f := fun s : ℂ => X.pr (σ (w + s • v)).1) (h_step_51029.aux_sym_5420 _ hpr.2)
        (hτ.restrictScalars (𝕜 := ℝ))
    · have hw : MvPolynomial.eval (w + t • v) h ≠ 0 := (hS.mem _ h_step_50922).1
      exact (le_of_mvpoly_complex_lem_6 aux_sym_3181 hS aux_sym_8036 X hφ hw).2 _ ⟨_, h_step_50922, rfl⟩
  · intro t ht
    have h0 := (le_of_mvpoly_complex_lem_6 aux_sym_3181 hS aux_sym_8036 X hφ aux_sym_9449).1
    rw [hV _ (mem_ball_self hr')] at h0
    obtain ⟨h_step_6593, h_step_41279, -⟩ := h0
    have hw : MvPolynomial.eval (w + t • v) h ≠ 0 :=
      (hS.mem _ ((hB h_step_6593 h_step_41279).2 _ (hball t ht))).1
    have hm := (le_of_mvpoly_complex_lem_6 aux_sym_3181 hS aux_sym_8036 X hφ hw).1
    rw [hV _ (hball t ht)] at hm
    obtain ⟨σ, hσ, h_step_44511⟩ := hm
    exact ⟨_, ⟨σ, hσ, rfl⟩, h_step_44511⟩

private theorem complex_norm_le_of_mvpoly_lem (aux_sym_7023 : mvpolySubgroupComplexDef_23) (hS : MvpolySubgroupComplexStruct6 h S Γ) (X : AuxStruct325 S Γ g') {φ : complexDef_360 g' → ℝ}
    (h_step_51029 : aux_decl_1008 φ) (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v) (F : ℂ → d → ℂ)
    (hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ Real.exp (-(2 * Real.pi)) →
      ∀ x ∈ complexDef_131 X φ (F z), x ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := by
  classical
  set f : ℂ → d → ℂ := fun u => F (cexp (2 * Real.pi * I * u)) with h_step_21895
  have hnorm : ∀ u : ℂ, ‖cexp (2 * Real.pi * I * u)‖ = Real.exp (-(2 * Real.pi * u.im)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have aux_sym_7472 : ∀ u ∈ AuxNs14, 0 < ‖cexp (2 * Real.pi * I * u)‖ ∧ ‖cexp (2 * Real.pi * I * u)‖ < 1 := by
    intro u hu
    have hu' : 0 < u.im := hu
    rw [hnorm]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    have := Real.pi_pos
    nlinarith
  have hopen : IsOpen AuxNs14 := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ f AuxNs14 := by
    intro u hu
    obtain ⟨h0, h1⟩ := aux_sym_7472 u hu
    have aux_sym_4200 : DifferentiableAt ℂ (fun u : ℂ => cexp (2 * Real.pi * I * u)) u :=
      ((differentiableAt_id.const_mul (2 * Real.pi * I)).cexp)
    exact ((hF _ h0 h1).1.comp u aux_sym_4200).differentiableWithinAt
  have h_step_35405 : AnalyticOnNhd ℂ f AuxNs14 := hdiff.analyticOnNhd hopen
  have hfne : ∀ u ∈ AuxNs14, MvPolynomial.eval (f u) h ≠ 0 := fun u hu =>
    (hF _ (aux_sym_7472 u hu).1 (aux_sym_7472 u hu).2).2
  obtain ⟨C, hC⟩ := aux_sym_7023 g d e h S Γ hS g' X φ h_step_51029 hφ f h_step_35405 hfne
  refine ⟨|C|, abs_nonneg C, fun z h_step_18726 aux_sym_10234 x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hx
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := norm_pos_iff.mp h_step_18726
  have aux_sym_5417 : Real.log ‖z‖ ≤ -(2 * Real.pi) := (Real.log_le_iff_le_exp h_step_18726).mpr aux_sym_10234
  set u : ℂ := ⟨Complex.arg z / (2 * Real.pi), -Real.log ‖z‖ / (2 * Real.pi)⟩ with hu
  have h_step_12282 : cexp (2 * Real.pi * I * u) = z := by
    have : 2 * Real.pi * I * u = Complex.log z := by
      apply Complex.ext
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_re]
        field_simp
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_im]
        field_simp
    rw [this, Complex.exp_log hz]
  have hfu : f u = F z := by simp only [h_step_21895, h_step_12282]
  have aux_sym_8919 : |u.re| ≤ 1 := by
    have ha := Complex.abs_arg_le_pi z
    simp only [hu]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    linarith
  have aux_sym_6739 : 1 ≤ u.im := by
    simp only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := hC u aux_sym_8919 aux_sym_6739 q (by rw [hfu]; exact hq)
  have hl : 0 ≤ Real.log u.im := Real.log_nonneg aux_sym_6739
  have hui : u.im = -Real.log ‖z‖ / (2 * Real.pi) := rfl
  rw [hui] at hb hl
  calc φ (X.pr q.1) ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := hb
    _ ≤ |C| + |C| * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

private theorem eventually_filter_le_lem_48 (C k : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L in atTop, M ≤ L ∧ C + C * Real.log ((L + k) / (2 * Real.pi)) ≤ ε * L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  have aux_sym_5417 := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [aux_sym_5417, eventually_ge_atTop M, eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop (|k| / (2 * Real.pi - 1)), eventually_ge_atTop (2 * Real.pi + |k|)]
    with L hL hM hC aux_sym_6640 aux_sym_969
  refine ⟨hM, ?_⟩
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  have h_step_25146 : 0 < L := by linarith [abs_nonneg k]
  have hy1 : 1 ≤ (L + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h_step_12079 : |k| ≤ L * (2 * Real.pi - 1) := (div_le_iff₀ (by linarith)).mp aux_sym_6640
  have hyL : (L + k) / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_step_17229 : 0 ≤ Real.log ((L + k) / (2 * Real.pi)) := Real.log_nonneg hy1
  have h_step_40477 : Real.log ((L + k) / (2 * Real.pi)) ≤ Real.log L := Real.log_le_log (by linarith) hyL
  have hL' : Real.log L ≤ ε / (2 * (|C| + 1)) * L := by
    have := le_abs_self (Real.log L)
    simp only [Real.norm_eq_abs, id, abs_of_pos h_step_25146] at hL
    linarith
  have hC' : 2 * |C| ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hC; linarith
  have h_step_43002 : |C| * (ε / (2 * (|C| + 1)) * L) ≤ ε * L / 2 := by
    have h1 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |C| * (ε / (2 * (|C| + 1)) * L) = |C| / (|C| + 1) * (ε * L / 2) := by
      field_simp
    rw [h2]; exact mul_le_of_le_one_left (by positivity) h1
  calc C + C * Real.log ((L + k) / (2 * Real.pi))
      ≤ |C| + |C| * Real.log ((L + k) / (2 * Real.pi)) :=
        add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) h_step_17229)
    _ ≤ |C| + |C| * (ε / (2 * (|C| + 1)) * L) := by
        gcongr; exact h_step_40477.trans hL'
    _ ≤ ε * L := by linarith

private theorem eventually_nhds_le_of_mvpoly_lem (aux_sym_3181 : auxDef_1825) (aux_sym_7023 : mvpolySubgroupComplexDef_23) (hS : MvpolySubgroupComplexStruct6 h S Γ) (aux_sym_8036 : S.Nonempty)
    (X : AuxStruct325 S Γ g') {φ : complexDef_360 g' → ℝ} (h_step_51029 : aux_decl_1008 φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (aux_sym_5944 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {a : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] a, complexDef_346 X φ (w + t • (w' - w)) ≤ ε * -Real.log ‖t - a‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Z.erase a).finite_toSet.isClosed.isOpen_compl a (by simp)
  have hoff : ∀ t : ℂ, t ≠ a → dist t a < r →
      MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t aux_sym_7163 hdist h0
    have := hball (mem_ball.mpr hdist)
    exact this (by simpa [Finset.mem_erase, aux_sym_7163] using (aux_sym_5944 t).2 h0)
  set F : ℂ → d → ℂ := fun z => w + (a + (r : ℂ) * z) • (w' - w) with h_step_29193
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z h_step_18726 aux_sym_10234
    refine ⟨by fun_prop, hoff _ ?_ ?_⟩
    · intro he
      have : (r : ℂ) * z = 0 := by linear_combination he
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr.ne' (by exact_mod_cast h1)
      · exact h_step_18726.ne' (by simp [h1])
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
  obtain ⟨C, -, hC⟩ := complex_norm_le_of_mvpoly_lem aux_sym_7023 hS X h_step_51029 hφ F hF
  have hlim : Tendsto (fun t : ℂ => -Real.log ‖t - a‖) (𝓝[≠] a) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a))
  filter_upwards [hlim.eventually (eventually_filter_le_lem_48 C (Real.log r) hε (2 * Real.pi - Real.log r)),
    self_mem_nhdsWithin] with t ⟨hM, hbound⟩ aux_sym_7163
  have h_step_8479 : t - a ≠ 0 := sub_ne_zero.mpr aux_sym_7163
  have hn : 0 < ‖t - a‖ := norm_pos_iff.mpr h_step_8479
  set z : ℂ := (t - a) / (r : ℂ) with h_step_4499
  have h_step_2550 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_step_9177 : F z = w + t • (w' - w) := by
    simp only [h_step_29193, h_step_4499]; congr 2; field_simp; ring
  have h_step_45960 : ‖z‖ = ‖t - a‖ / r := by
    rw [h_step_4499, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h_step_18726 : 0 < ‖z‖ := by rw [h_step_45960]; positivity
  have h_step_26775 : -Real.log ‖z‖ = -Real.log ‖t - a‖ + Real.log r := by
    rw [h_step_45960, Real.log_div hn.ne' hr.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp h_step_18726]; linarith
  have aux_sym_10234 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h_step_15790 := (hF z h_step_18726 aux_sym_10234).2
  rw [h_step_9177] at h_step_15790
  have hmem := (le_of_mvpoly_complex_lem_6 aux_sym_3181 hS aux_sym_8036 X hφ h_step_15790).1
  rw [← h_step_9177] at hmem
  have := hC z h_step_18726 hzs _ hmem
  rw [h_step_9177, h_step_26775] at this
  linarith

private theorem complex_eventually_le_of_mvpoly_lem_4 (aux_sym_3181 : auxDef_1825) (aux_sym_7023 : mvpolySubgroupComplexDef_23) (hS : MvpolySubgroupComplexStruct6 h S Γ) (aux_sym_8036 : S.Nonempty)
    (X : AuxStruct325 S Γ g') {φ : complexDef_360 g' → ℝ} (h_step_51029 : aux_decl_1008 φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (aux_sym_5944 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Bornology.cobounded ℂ, complexDef_346 X φ (w + t • (w' - w)) ≤ ε * Real.log ‖t‖ := by
  obtain ⟨R, hR, h_step_42381⟩ := (Z.finite_toSet.isBounded).exists_pos_norm_lt
  have hoff : ∀ t : ℂ, R < ‖t‖ → MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t ht h0
    exact absurd (h_step_42381 t ((aux_sym_5944 t).2 h0)) (not_lt.mpr ht.le)
  set F : ℂ → d → ℂ := fun z => w + ((R : ℂ) / z) • (w' - w) with h_step_29193
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z h_step_18726 aux_sym_10234
    have hz : z ≠ 0 := norm_pos_iff.mp h_step_18726
    refine ⟨?_, hoff _ ?_⟩
    · exact (((differentiableAt_const _).div differentiableAt_id hz).smul_const _).const_add _
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, lt_div_iff₀ h_step_18726]
      nlinarith
  obtain ⟨C, -, hC⟩ := complex_norm_le_of_mvpoly_lem aux_sym_7023 hS X h_step_51029 hφ F hF
  have hlim : Tendsto (fun t : ℂ => Real.log ‖t‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  filter_upwards [hlim.eventually (eventually_filter_le_lem_48 C (-Real.log R) hε (2 * Real.pi + Real.log R)),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ⟨hM, hbound⟩ aux_sym_799
  have hn : 0 < ‖t‖ := by linarith
  have aux_sym_9449 : t ≠ 0 := norm_pos_iff.mp hn
  set z : ℂ := (R : ℂ) / t with h_step_4499
  have h_step_51366 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h_step_9177 : F z = w + t • (w' - w) := by
    simp only [h_step_29193, h_step_4499]; congr 2; field_simp
  have h_step_45960 : ‖z‖ = R / ‖t‖ := by
    rw [h_step_4499, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h_step_18726 : 0 < ‖z‖ := by rw [h_step_45960]; positivity
  have h_step_26775 : -Real.log ‖z‖ = Real.log ‖t‖ + -Real.log R := by
    rw [h_step_45960, Real.log_div hR.ne' hn.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp h_step_18726]; linarith
  have aux_sym_10234 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h_step_15790 := (hF z h_step_18726 aux_sym_10234).2
  rw [h_step_9177] at h_step_15790
  have hmem := (le_of_mvpoly_complex_lem_6 aux_sym_3181 hS aux_sym_8036 X hφ h_step_15790).1
  rw [← h_step_9177] at hmem
  have := hC z h_step_18726 hzs _ hmem
  rw [h_step_9177, h_step_26775] at this
  linarith

private theorem eq_of_mvpoly_complex_lem_17 (aux_sym_3181 : auxDef_1825) (aux_sym_5555 : AuxNs452) (aux_sym_7023 : mvpolySubgroupComplexDef_23) (hS : MvpolySubgroupComplexStruct6 h S Γ)
    (aux_sym_8036 : S.Nonempty) (X : AuxStruct325 S Γ g') {φ : complexDef_360 g' → ℝ} (h_step_51029 : aux_decl_1008 φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v) {w w' : d → ℂ}
    (hw : MvPolynomial.eval w h ≠ 0) (hw' : MvPolynomial.eval w' h ≠ 0) :
    complexDef_346 X φ w = complexDef_346 X φ w' := by
  obtain ⟨Z, aux_sym_5944⟩ := mvpoly_complex_iff_lem_3 w' hw
  have key := aux_sym_5555 Z (fun t => complexDef_346 X φ (w + t • (w' - w)))
    (fun t0 aux_sym_9449 => complex_lem_67 aux_sym_3181 hS aux_sym_8036 X h_step_51029 hφ w w' (mt (aux_sym_5944 t0).2 aux_sym_9449))
    (fun _ _ _ hε => eventually_nhds_le_of_mvpoly_lem aux_sym_3181 aux_sym_7023 hS aux_sym_8036 X h_step_51029 hφ w w' Z aux_sym_5944 hε)
    (fun ε hε => complex_eventually_le_of_mvpoly_lem_4 aux_sym_3181 aux_sym_7023 hS aux_sym_8036 X h_step_51029 hφ w w' Z aux_sym_5944 hε)
    0 (fun h0 => hw (by simpa using (aux_sym_5944 0).1 h0)) 1 (fun h1 => hw' (by simpa using (aux_sym_5944 1).1 h1))
  simpa using key

end h_step_16777

theorem aux_lem_10763 : auxDef_10470 := by
  intro aux_sym_3181 aux_sym_5555 aux_sym_7023 g d e _ _ h S Γ hS aux_sym_8036 g' X φ h_step_51029 hφ
  by_cases hex : ∃ aux_sym_6643, MvPolynomial.eval aux_sym_6643 h ≠ 0
  · obtain ⟨aux_sym_6643, hw0⟩ := hex
    refine ⟨complexDef_346 X φ aux_sym_6643, fun w hw => ?_⟩
    obtain ⟨⟨q, hq, hqv⟩, -⟩ := le_of_mvpoly_complex_lem_6 aux_sym_3181 hS aux_sym_8036 X hφ hw
    exact ⟨q, hq, hqv.trans (eq_of_mvpoly_complex_lem_17 aux_sym_3181 aux_sym_5555 aux_sym_7023 hS aux_sym_8036 X h_step_51029 hφ hw hw0)⟩
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hex⟩

end aux_sym_9078.aux_sym_5475
