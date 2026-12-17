import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma eq_of_complex_norm_lem_16 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    aux_sym_3547 (fun z => f z + a * h z) y v = aux_sym_3547 f y v + a * aux_sym_3547 h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h_step_23650 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, h_step_23650] with z hfz h_step_46627
    rw [fderiv_fun_add hfz (h_step_46627.const_mul a), fderiv_const_mul h_step_46627]
  have aux_sym_7270 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_step_53698 : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_step_35422 : DifferentiableAt ℝ (fun z => a • fderiv ℝ h z) y := h_step_53698.const_smul a
  unfold aux_sym_3547
  rw [heq.fderiv_eq, fderiv_fun_add aux_sym_7270 h_step_35422, fderiv_fun_const_smul h_step_53698]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma eq_of_nhds_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : aux_sym_3547 f y v = aux_sym_3547 h y v := by
  unfold aux_sym_3547
  rw [hfh.fderiv.fderiv_eq]

private lemma aux_eq_lem_15146 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    aux_sym_3547 (fun z => f z + b) y v = aux_sym_3547 f y v := by
  unfold aux_sym_3547
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma aux_lem_15081 {k : ℕ} : ContDiff ℝ ∞ (aux_decl_156 : (Fin k → AuxStruct22 N) → ℝ) := by
  have hE : ∀ a b : Fin k, ContDiff ℝ ∞ fun B : Fin k → AuxStruct22 N => star (B a) ⬝ᵥ B b := by
    intro a b
    simp only [dotProduct]
    refine ContDiff.sum fun i _ => ?_
    refine ContDiff.mul ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun B : Fin k → AuxStruct22 N => B a i :=
        (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (AuxStruct22 N) a)
      exact (Complex.conjCLE.contDiff).comp h1
    · exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (AuxStruct22 N) b)
  have aux_sym_6395 : ContDiff ℝ ∞ fun B : Fin k → AuxStruct22 N => (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => ?_
    refine ContDiff.const_smul _ ?_
    exact contDiff_prod fun i _ => hE _ _
  exact Complex.reCLM.contDiff.comp aux_sym_6395

private lemma aux_lem_2878 : ContDiff ℝ ∞ (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma complex_analytic_lem_32 {χ : AuxStruct22 n → AuxStruct22 N} {U : Set (AuxStruct22 n)} (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) {t : AuxStruct22 n} (ht : t ∈ U) : AnalyticAt ℂ (complexDerivDef_41 χ) t := by
  rw [show complexDerivDef_41 χ = fun x i => complexDerivDef_41 χ x i from rfl, analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [complexDerivDef_41] using hχ t ht
  · have h1 : AnalyticAt ℂ (fderiv ℂ χ) t := hχ.fderiv_of_isOpen hU t ht
    have h2 : AnalyticAt ℂ (fun x => (ContinuousLinearMap.apply ℂ (AuxStruct22 N) (aux_decl_1015 j)) (fderiv ℂ χ x)) t :=
      (ContinuousLinearMap.apply ℂ (AuxStruct22 N) (aux_decl_1015 j)).analyticAt _ |>.comp h1
    simpa [complexDerivDef_41] using h2

private lemma norm_log_eq_zero_of_complex_lem (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : AnalyticAt ℂ g y) (hy : g y ≠ 0) (v : E) :
    aux_sym_3547 (fun z => Real.log (‖g z‖ ^ 2)) y v = 0 := by
  set G : E → AuxStruct22 1 := fun z _ => g z with h_step_15761
  have h_step_6545 : AnalyticAt ℂ G y := analyticAt_pi_iff.2 fun _ => hg
  have aux_sym_8036 : G y ≠ 0 := fun h => hy (congrFun h 0)
  have h_step_36865 : ContDiff ℝ 2 (aux_sym_1914 : AuxStruct22 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : aux_sym_1914 (G y) ≠ 0 := by simp [aux_sym_1914, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (aux_sym_1914 x)) (G y) := h_step_36865.contDiffAt.log hpos
  have h_step_55675 : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : AuxStruct22 1 => Real.log (aux_sym_1914 x)) ∘ G := by
    funext z; simp [aux_sym_1914, G]
  rw [h_step_55675, hL.2.1 E (AuxStruct22 1) (fun x => Real.log (aux_sym_1914 x)) G y v hcd h_step_6545, ((hG 1 0).2 (G y) aux_sym_8036).2 _ |>.1]
  simp only [aux_decl_566, aux_sym_1914, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring


private lemma aux_sym_3368 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → AuxStruct22 N} {x : E}
    (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (f s) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hf i)

private lemma sum_eq_of_mvpoly_complex_lem_3 {R P m : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N)
    (a : Fin m → ℂ) (c : Fin m → AuxStruct22 R) : aux_decl_119 σ y (∑ k, a k • c k) = ∑ k, a k • aux_decl_119 σ y (c k) := by
  funext l
  simp only [aux_decl_119, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma complex_analytic_lem_60 (C : Pair N n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E → AuxStruct22 N} {c : E → Fin n → AuxStruct22 C.R} {x : E} (hX : AnalyticAt ℂ X x) (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun s => C.aux_sym_77 (X s) (c s)) x := by
  rw [analyticAt_pi_iff]
  intro b
  rw [analyticAt_pi_iff]
  intro a
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa [Pair.aux_sym_77] using aux_sym_3368 hX (C.euler a)
  · simp only [Pair.aux_sym_77, Fin.cons_succ, aux_decl_119]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (aux_sym_3368 hX _)

private lemma det_norm_eq_of_matrix_lem (hG : sum_aux_7) (C : Pair N n) {y : AuxStruct22 N} {c : Fin n → AuxStruct22 C.R}
    (D : AuxStruct22 n →L[ℂ] AuxStruct22 N) (hc : C.AuxNs146 y c) (hD : ∀ j, aux_decl_119 C.field y (c j) = D (aux_decl_1015 j))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.AuxNs146 y (fun j => ∑ k, M j k • c k) ∧ (∀ j, aux_decl_119 C.field y (∑ k, M j k • c k) = D (M j)) ∧
      aux_decl_156 (C.aux_sym_77 y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * aux_decl_156 (C.aux_sym_77 y c) := by
  have h_step_39252 : ∀ i, D (M i) = ∑ k, M i k • D (aux_decl_1015 k) := by
    intro i
    have : M i = ∑ k, M i k • aux_decl_1015 k := by
      ext l
      simp [aux_decl_1015, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have h_step_50466 : C.aux_sym_77 y (fun j => ∑ k, M j k • c k) = fun a => ∑ b, M' a b • C.aux_sym_77 y c b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', Pair.aux_sym_77, Fin.sum_univ_succ]
    · simp [M', Pair.aux_sym_77, Fin.sum_univ_succ, sum_eq_of_mvpoly_complex_lem_3]
  have aux_sym_6395 : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, aux_sym_8385⟩ := (hG C.P (n + 1)).1 (C.aux_sym_77 y c)
  have h_step_8739 : aux_decl_156 (C.aux_sym_77 y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * aux_decl_156 (C.aux_sym_77 y c) := by
    rw [h_step_50466, aux_sym_8385 M', aux_sym_6395]
  refine ⟨⟨hc.1, ?_⟩, fun j => ?_, h_step_8739⟩
  · have h0 : 0 < aux_decl_156 (C.aux_sym_77 y c) := hpos.2 hc.2
    have aux_sym_7333 : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG C.P (n + 1)).1 _).2.1.1 (by rw [h_step_8739]; positivity)
  · rw [sum_eq_of_mvpoly_complex_lem_3, h_step_39252]
    simp only [hD]

private lemma aux_le_lem_10336 {C : aux_sym_1527 N n} {δ D : ℝ} {z : AuxStruct22 N} (hD : ∀ φ, C.auxDef_8313 δ φ → -D ≤ φ z)
    {φ : AuxStruct22 N → ℝ} (hφ : C.auxDef_8313 δ φ) : C.auxDef_780 δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma aux_le_lem_1401 (hS : complexEventuallyNhdsDef_28) {C : aux_sym_1527 N n} {δ D : ℝ} (hn : 0 < n) {z : AuxStruct22 N}
    (hD : ∀ φ, C.auxDef_8313 δ φ → -D ≤ φ z) : -D ≤ C.auxDef_780 δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma aux_lt_lem_1110 (hS : complexEventuallyNhdsDef_28) {C : aux_sym_1527 N n} {δ : ℝ} (hn : 0 < n) (z : AuxStruct22 N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.auxDef_8313 δ φ ∧ φ z < C.auxDef_780 δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.auxDef_8313 δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩


private def aux_sym_6383 (C : Pair N n) (δ : ℝ) (χ : AuxStruct22 n → AuxStruct22 N) (c : AuxStruct22 n → Fin n → AuxStruct22 C.R)
    (g : AuxStruct22 n → ℂ) (s : AuxStruct22 n) : ℝ :=
  (1 + δ) * Real.log (aux_decl_156 (C.aux_sym_77 (χ s) (c s))) - ((n + 1) * (C.k + 1) - δ) * Real.log (aux_sym_1914 (χ s)) -
    (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  unfold aux_sym_1914
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩

private lemma of_complex_lem_336 (hG : sum_aux_7) {C : Pair N n} {δ : ℝ} {U : Set (AuxStruct22 n)}
    {χ : AuxStruct22 n → AuxStruct22 N} {c : AuxStruct22 n → Fin n → AuxStruct22 C.R} {g : AuxStruct22 n → ℂ} (hχ : AnalyticOnNhd ℂ χ U)
    (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U) {s : AuxStruct22 n} (hs : s ∈ U)
    (hb : C.AuxNs146 (χ s) (c s)) (hgs : g s ≠ 0) : ContDiffAt ℝ ∞ (aux_sym_6383 C δ χ c g) s := by
  have hV : ContDiffAt ℝ ∞ (fun s => C.aux_sym_77 (χ s) (c s)) s :=
    ((complex_analytic_lem_60 C (hχ s hs) (hc s hs)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h_step_46364 : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h_step_8739 : 0 < aux_decl_156 (C.aux_sym_77 (χ s) (c s)) := ((hG C.P (n + 1)).1 _).2.1.2 hb.2
  have h_step_36865 : 0 < aux_sym_1914 (χ s) := aux_lt_lem_788 hb.1.1
  unfold aux_sym_6383
  exact ((contDiffAt_const.mul ((aux_lem_15081.contDiffAt.comp s hV).log h_step_8739.ne')).sub
    (contDiffAt_const.mul ((aux_lem_2878.contDiffAt.comp s hX).log h_step_36865.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s h_step_46364).log (by simp [hgs])))

private lemma complex_deriv_eq_of_eventually_lem_2 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {U : Set (AuxStruct22 n)} {χ : AuxStruct22 n → AuxStruct22 N} {c : AuxStruct22 n → Fin n → AuxStruct22 C.R} {g : AuxStruct22 n → ℂ}
    (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.AuxNs146 (χ t) (c t) ∧ g t ≠ 0) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ)
    {ψ' : AuxStruct22 n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : AuxStruct22 n} (ht₀ : t₀ ∈ U)
    (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + aux_sym_6383 C.toPair δ χ c g s = ψ' s) (v : AuxStruct22 n) :
    C.aux_sym_198 δ φ (χ t₀) (fderiv ℂ χ t₀ v) = aux_sym_3547 ψ' t₀ v := by
  set L : ℂ → AuxStruct22 n := fun ζ => t₀ + ζ • v with h_step_47527
  have h_step_29984 : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h_step_14704 : L 0 = t₀ := by simp [h_step_47527]
  have h_step_30822 : HasDerivAt L v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t₀
    rw [one_smul] at h
    exact h
  have h_step_44441 : Tendsto L (𝓝 0) (𝓝 t₀) := by
    have := h_step_29984.continuousAt.tendsto; rwa [h_step_14704] at this
  have h_step_13388 : AnalyticAt ℂ (χ ∘ L) 0 := by
    have := hχ t₀ ht₀; rw [← h_step_14704] at this; exact this.comp h_step_29984
  have aux_sym_10160 : AnalyticAt ℂ (c ∘ L) 0 := by
    have := hc t₀ ht₀; rw [← h_step_14704] at this; exact this.comp h_step_29984
  have h_step_20364 : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.AuxNs146 ((χ ∘ L) ζ) ((c ∘ L) ζ) := by
    filter_upwards [h_step_44441 (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, h_step_2902⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (c ∘ L) 0 h_step_13388 aux_sym_10160 h_step_20364
  have h_step_54353 : (χ ∘ L) 0 = χ t₀ := by simp [h_step_14704]
  have h_step_17414 : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have h_step_21211 : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (h_step_21211.comp_hasDerivAt_of_eq 0 h_step_30822 h_step_14704.symm).deriv
  rw [h_step_54353, h_step_17414] at h_step_2902
  rw [← h_step_2902]
  have hloc : (fun ζ => C.aux_sym_1459 δ φ ((χ ∘ L) ζ) ((c ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [h_step_44441 heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, Pair.aux_sym_1459] at hζ ⊢
    unfold aux_sym_6383 at hζ
    linarith
  have h_step_54951 : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← h_step_14704] at this; exact this.comp h_step_29984
  have h_step_32170 : (g ∘ L) 0 ≠ 0 := by simpa [h_step_14704] using (hfr t₀ ht₀).2
  have h_step_5535 : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (h_step_29984.contDiffAt.restrict_scalars ℝ)
  have h_step_11388 : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (h_step_54951.contDiffAt.restrict_scalars ℝ)
  rw [eq_of_nhds_lem_4 hloc, eq_of_complex_norm_lem_16 _ h_step_5535 h_step_11388, norm_log_eq_zero_of_complex_lem hL hG h_step_54951 h_step_32170, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (AuxStruct22 n) ψ' L 0 1 (by rw [h_step_14704]; exact hψ'.contDiffAt.of_le (by norm_num)) h_step_29984
  rw [hchain, h_step_14704, h_step_30822.hasFDerivAt.fderiv]
  simp

private lemma of_complex_exp_lem_3 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582) (hE : AuxNs289) (hF : aux_decl_748)
    (hS : complexEventuallyNhdsDef_28) (h_step_38920 : eventuallyNhdsDef_2) {C : aux_sym_1527 N n} {δ : ℝ} {U : Set (AuxStruct22 n)} {χ : AuxStruct22 n → AuxStruct22 N}
    {c : AuxStruct22 n → Fin n → AuxStruct22 C.R} {g : AuxStruct22 n → ℂ} {w : AuxStruct22 n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.AuxNs564 (χ t) (complexDerivDef_41 χ t) ∧ C.AuxNs146 (χ t) (c t) ∧
      (∀ j, aux_decl_119 C.field (χ t) (c t j) = fderiv ℂ χ t (aux_decl_1015 j)) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = aux_sym_6383 C.toPair δ χ c g t + C.auxDef_780 δ (χ t)) {t₀ : AuxStruct22 n} (ht₀ : t₀ ∈ U)
    {D κ : ℝ} (hD : ∀ φ, C.auxDef_8313 δ φ → -D ≤ φ (χ t₀)) (hκ : 0 < κ)
    (hq : κ * (Real.exp D * aux_sym_1914 (χ t₀) ^ ((n + 1) * (C.k + 1))) ≤ aux_decl_156 (C.aux_sym_77 (χ t₀) (c t₀)))
    {ψ : AuxStruct22 n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : matrixDetComplexDef_14 κ ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨h_step_30908, hb₀, h_step_19176, -⟩ := hfr t₀ ht₀
  have hbg : ∀ t ∈ U, C.AuxNs146 (χ t) (c t) ∧ g t ≠ 0 := fun t ht => ⟨(hfr t ht).2.1, (hfr t ht).2.2.2⟩
  set y := χ t₀ with hy
  set ψ' : AuxStruct22 n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have h_step_32851 : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : AuxStruct22 n → ℝ := fun s => ψ' s - aux_sym_6383 C.toPair δ χ c g s with hΨ
  have h_step_11151 : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact h_step_32851.contDiffAt.sub (of_complex_lem_336 hG hχ hc hg hs (hbg s hs).1 (hbg s hs).2)
  obtain ⟨φ', h_step_31563, h_step_49539⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) h_step_30908.2.2 h_step_11151
  have h_step_17579 : Ψ t₀ = C.auxDef_780 δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have h_step_54095 : φ' y = C.auxDef_780 δ y := by rw [h_step_49539.self_of_nhds, h_step_17579]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (h_step_49539.and hmax)
  have aux_sym_398 : ∀ᶠ z in 𝓝[C.aux_sym_8060] y, ∀ η > 0, ∃ φ, C.auxDef_8313 δ φ ∧ φ z < φ' z + η := by
    have aux_sym_5649 := ((hC N n C.toCone).2.2 y h_step_30908.1).2.2.2.2 χ t₀ (hχ t₀ ht₀) rfl
      (by filter_upwards [hU.mem_nhds ht₀] with s hs using (hfr s hs).1) _ hW
    filter_upwards [aux_sym_5649, self_mem_nhdsWithin] with z hzs hz η hη
    obtain ⟨s, ⟨hsU, h_step_54237, h_step_45947⟩, a, rfl⟩ := hzs
    have ha : a ≠ 0 := by rintro rfl; exact hz.1 (zero_smul _ _)
    obtain ⟨φ, hφ, h_step_966⟩ := aux_lt_lem_1110 hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, h_step_31563.2 a (χ s) ha, h_step_54237]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at h_step_45947
    simp only [hΨ, hψ']
    linarith
  have aux_sym_6395 : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨h_step_38941, h_step_12272, h_step_26760⟩ := det_norm_eq_of_matrix_lem hG C.toPair (fderiv ℂ χ t₀) hb₀ h_step_19176 M aux_sym_6395
  have hsup : C.auxDef_2433 δ φ' y := by
    refine ⟨fun j => ∑ k, M j k • c t₀ k, h_step_38941, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + aux_sym_6383 C.toPair δ χ c g s = ψ' s := by
        filter_upwards [h_step_49539] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.aux_sym_198 δ φ' y (aux_decl_119 C.field y (∑ k, M j k • c t₀ k)) = ∑ j, aux_sym_3547 ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [h_step_12272 j, complex_deriv_eq_of_eventually_lem_2 hL hG hF hU hχ hc hg hbg h_step_31563 h_step_32851 ht₀ heq (M j)]
            exact aux_eq_lem_15146 ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · rw [h_step_26760, h_step_54095]
      have hP : 0 ≤ aux_sym_1914 y ^ ((n + 1) * (C.k + 1)) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have aux_sym_4200 : Real.exp (-C.auxDef_780 δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [aux_le_lem_1401 hS hn hD])
      have h1 : Real.exp (-C.auxDef_780 δ y) * aux_sym_1914 y ^ ((n + 1) * (C.k + 1)) ≤
          Real.exp D * aux_sym_1914 y ^ ((n + 1) * (C.k + 1)) :=
        mul_le_mul_of_nonneg_right aux_sym_4200 hP
      have h2 : κ * (Real.exp D * aux_sym_1914 y ^ ((n + 1) * (C.k + 1))) <
          κ * (‖M.det‖ ^ 2 * aux_decl_156 (C.aux_sym_77 y (c t₀))) := by
        have hG₀ : 0 < aux_decl_156 (C.aux_sym_77 y (c t₀)) := ((hG C.P (n + 1)).1 _).2.1.2 hb₀.2
        have h3 := mul_lt_mul_of_pos_right hM hG₀
        rw [← mul_assoc]
        linarith
      linarith [lt_of_mul_lt_mul_left h2 hκ.le]
  obtain ⟨φ, hφ, h_step_966⟩ := h_step_38920 N n C δ φ' y hn h_step_31563 hsup aux_sym_398
  have := aux_le_lem_10336 hD hφ
  linarith

theorem aux_lem_18479 : auxDef_1795 := by
  intro hL hG hC hE hF hS h_step_38920 N n C δ U χ c g w hn hU hχ hc hg hw
  have hfr : ∀ t ∈ U, C.AuxNs564 (χ t) (complexDerivDef_41 χ t) ∧ C.AuxNs146 (χ t) (c t) ∧
      (∀ j, aux_decl_119 C.field (χ t) (c t j) = fderiv ℂ χ t (aux_decl_1015 j)) ∧ g t ≠ 0 :=
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1, (hw t ht).2.2.2.1⟩
  have hw' : ∀ t ∈ U, w t = aux_sym_6383 C.toPair δ χ c g t + C.auxDef_780 δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.2.2.1]; simp only [Pair.aux_sym_1459, aux_sym_6383]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (aux_sym_6383 C.toPair δ χ c g) t := fun t ht =>
    (of_complex_lem_336 hG hχ hc hg ht (hfr t ht).2.1 (hfr t ht).2.2.2).continuousAt
  have aux_sym_7917 : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.auxDef_8313 δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := aux_sym_7917 t ht
    obtain ⟨φ, hφ, h_step_966⟩ := aux_lt_lem_1110 hS hn (χ t) (sub_pos.2 ha)
    have h_step_20209 : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds h_step_20209)).comp (hχ t ht).continuousAt
    have hk : aux_sym_6383 C.toPair δ χ c g t + φ (χ t) < a := by rw [hw' t ht] at h_step_966; linarith
    have aux_sym_398 := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [aux_sym_398, hD] with s hs h_step_33768
    simp only [Pi.add_apply] at hs
    rw [hw' s h_step_33768.1]
    linarith [aux_le_lem_10336 h_step_33768.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := aux_sym_7917 t ht
    refine ⟨aux_sym_6383 C.toPair δ χ c g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (aux_sym_6383 C.toPair δ χ c g t)))]
      with s h_step_33768 hs
    rw [hw' s h_step_33768.1]
    linarith [aux_le_lem_1401 hS hn h_step_33768.2]
  · intro t ht
    obtain ⟨D, hD⟩ := aux_sym_7917 t ht
    have hG₀ : 0 < aux_decl_156 (C.aux_sym_77 (χ t) (c t)) := ((hG C.P (n + 1)).1 _).2.1.2 (hfr t ht).2.1.2
    have h_step_36865 : 0 < aux_sym_1914 (χ t) := aux_lt_lem_788 (hfr t ht).1.1.1
    set κ := aux_decl_156 (C.aux_sym_77 (χ t) (c t)) / (2 * (Real.exp D * aux_sym_1914 (χ t) ^ ((n + 1) * (C.k + 1)))) with h_step_27772
    have hκ : 0 < κ := by positivity
    have hqt : 0 < aux_decl_156 (C.aux_sym_77 (χ t) (c t)) - κ * (Real.exp D * aux_sym_1914 (χ t) ^ ((n + 1) * (C.k + 1))) := by
      have h_step_48330 : κ * (Real.exp D * aux_sym_1914 (χ t) ^ ((n + 1) * (C.k + 1))) = aux_decl_156 (C.aux_sym_77 (χ t) (c t)) / 2 := by
        rw [h_step_27772]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => aux_decl_156 (C.aux_sym_77 (χ s) (c s)) -
        κ * (Real.exp D * aux_sym_1914 (χ s) ^ ((n + 1) * (C.k + 1)))) t :=
      (aux_lem_15081.continuous.continuousAt.comp (complex_analytic_lem_60 C.toPair (hχ t ht) (hc t ht)).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((aux_lem_2878.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, κ, hκ, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, h_step_33768⟩, hsq⟩ := hball hs
    exact of_complex_exp_lem_3 hL hG hC hE hF hS h_step_38920 hn hU hχ hc hg hfr hw' hsU h_step_33768 hκ
      (by simp at hsq; linarith) hψ hmax

end aux_sym_5167.AuxNs5459.AuxNs376
