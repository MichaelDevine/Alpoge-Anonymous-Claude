import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.LinearMapComplexNs6

noncomputable section

open Filter Topology

theorem complex_analytic_lem_102 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (aux_sym_1264 : ∀ x y, f (x + y) = f x + f y) (aux_sym_2955 : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := aux_sym_1264, map_smul' := fun c y => aux_sym_2955 c y } : E →ₗ[ℂ] F)).analyticAt x

theorem complex_deriv_eq_of_norm_lem_5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem eventually_lt_of_tendsto_filter_lem {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in aux_sym_10496, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem eventually_norm_lt_lem_2 {ℓ : ℕ} (π : aux_sym_5591 ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in aux_sym_10496, ‖π.lam m‖ < ε := by
  have := π.aux_sym_4491.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem norm_lt_of_tendsto_filter_lem_2 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ}
    (hA : aux_sym_7570 T π S) {ε : ℝ} (hε : 0 < ε) : aux_sym_7508 S (fun m x => ‖π.aux_sym_344 m x.2‖ < ε) := by
  filter_upwards [hA 1, eventually_lt_of_tendsto_filter_lem hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem continuous_lem_115 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold aux_sym_5591.arg aux_sym_5591.aux_sym_344 aux_sym_2758
  fun_prop

def auxDef_11625 {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem complex_analytic_lem_26 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (auxDef_11625 R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem complex_eq_lem_471 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (h_step_12408 : R 0 = 0)
    (v : Fin N → ℂ) : auxDef_11625 R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have h_step_44196 : R (0, 0) = 0 := h_step_12408
  simp [auxDef_11625, h_step_44196]

theorem eq_zero_of_complex_lem_100 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (h_step_12408 : R 0 = 0) :
    auxDef_11625 (N := N) R 0 = 0 := by
  exact complex_eq_lem_471 (N := N) h_step_12408 0

theorem complex_lem_338 {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    auxDef_11625 R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      auxDef_11625 R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [auxDef_11625]

theorem eq_of_complex_lem_624 {N ℓ : ℕ} {π' π : aux_sym_5591 ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.aux_sym_344 m E) = R (π'.lam m, π'.aux_sym_344 m E)) (y : X N ℓ) :
    auxDef_11625 R (π'.arg m y) = π.arg m y := by
  simp only [auxDef_11625, aux_sym_5591.arg]
  rw [← hm y.2]

def aux_sym_387 {ℓ : ℕ} (π₁ π₂ : aux_sym_5591 ℓ) : aux_sym_5591 ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  aux_sym_5045 m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.aux_sym_5045 m i
    · rw [Fin.append_right]; exact π₂.aux_sym_5045 m i
  aux_sym_4491 := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) aux_sym_10496 (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.aux_sym_4491 i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.aux_sym_4491 i

variable {ℓ : ℕ}

theorem aux_eq_lem_6457 (π₁ π₂ : aux_sym_5591 ℓ) (m : ℕ) (i : Fin π₁.r) :
    (aux_sym_387 π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem aux_eq_lem_15278 (π₁ π₂ : aux_sym_5591 ℓ) (m : ℕ) (i : Fin π₂.r) :
    (aux_sym_387 π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem aux_eq_lem_12161 (π₁ π₂ : aux_sym_5591 ℓ) (m : ℕ) (i : Fin π₂.p) :
    (aux_sym_387 π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem aux_eq_lem_9858 (π₁ π₂ : aux_sym_5591 ℓ) (i : Fin π₂.p) :
    (aux_sym_387 π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem eq_of_complex_lem_207 (π₁ π₂ : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (aux_sym_387 π₁ π₂).aux_sym_344 m E (Fin.castAdd π₂.p j) = π₁.aux_sym_344 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      aux_sym_2758 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem eq_of_complex_lem_680 (π₁ π₂ : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (aux_sym_387 π₁ π₂).aux_sym_344 m E (Fin.natAdd π₁.p j) = π₂.aux_sym_344 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      aux_sym_2758 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem aux_lem_18435 (π₁ π₂ : aux_sym_5591 ℓ) : AuxNs62 (aux_sym_387 π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    complex_analytic_lem_102 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (aux_eq_lem_6457 π₁ π₂ m i).symm)
    (funext fun j => (eq_of_complex_lem_207 π₁ π₂ m E j).symm)

theorem aux_lem_26108 (π₁ π₂ : aux_sym_5591 ℓ) : AuxNs62 (aux_sym_387 π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    complex_analytic_lem_102 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (aux_eq_lem_15278 π₁ π₂ m i).symm)
    (funext fun j => (eq_of_complex_lem_680 π₁ π₂ m E j).symm)

theorem of_norm_lem_25 {N : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} {π₁ π₂ : aux_sym_5591 ℓ} (h₁ : aux_sym_7570 T π₁ S)
    (h₂ : ∀ C : ℝ, aux_sym_7508 S (fun m x => ∀ j, ‖π₂.aux_sym_344 m x.2 j‖ ≤ T m ^ (-C))) :
    aux_sym_7570 T (aux_sym_387 π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(aux_sym_387 π₁ π₂).aux_sym_344 m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [eq_of_complex_lem_207]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [eq_of_complex_lem_680]; exact hm₂ x hx i

theorem aux_lem_16976 : aux_sym_2662.F.tendstoEventuallyNhdsDef := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, h_step_20959⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_step_13568⟩ := hB
  filter_upwards [eventually_norm_lt_lem_2 π hε, norm_lt_of_tendsto_filter_lem_2 hT hA hε, eventually_lt_of_tendsto_filter_lem hT hη hε, h_step_13568]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.aux_sym_344 m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((continuous_lem_115 π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => h_step_20959 _ hy

theorem aux_lem_12838 : aux_sym_2662.F.auxDef_11680 := aux_sym_2662.F.aux_lem_23191

theorem aux_lem_11176 : aux_sym_2662.F.auxDef_13497 := by
  intro N ℓ T S π₁ π₂
  refine ⟨aux_sym_387 π₁ π₂, aux_lem_18435 π₁ π₂, aux_lem_26108 π₁ π₂, fun h₁ h₂ => of_norm_lem_25 h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem aux_lem_31197 : aux_sym_2662.F.complexDef_315 := by
  intro N ℓ S π' π Φ f ⟨R, hR, h_step_12408, h_step_51115⟩ ⟨hΦ, γ, hγ, h_step_23016⟩
  refine ⟨fun w => Φ (auxDef_11625 R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (complex_analytic_lem_26 hR) (eq_zero_of_complex_lem_100 h_step_12408)
  · filter_upwards [h_step_23016, h_step_51115] with m hm h_step_53201 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, eq_of_complex_lem_624 h_step_53201 y]

theorem aux_lem_3563 : aux_sym_2662.F.linearMapComplexTendstoDef_2 := by
  intro N ℓ T hT S s π' π A P ⟨hsN, h_step_12497, hP⟩ ⟨R, hR, h_step_12408, h_step_51115⟩ hA'
  have h_step_24417 : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, h_step_22698⟩ := Metric.eventually_nhds_iff_ball.1 h_step_24417
  have h_step_41736 : aux_sym_7508 S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.aux_sym_344 m x.2)) := by
    filter_upwards [eventually_norm_lt_lem_2 π' hε, norm_lt_of_tendsto_filter_lem_2 hT hA' hε] with m h1 h2 x hx
    apply h_step_22698
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (auxDef_11625 (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (complex_analytic_lem_26 (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [eq_zero_of_complex_lem_100 h_step_12408] at this
  refine ⟨fun j w => P j (auxDef_11625 R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, h_step_29959, hnd, h_step_36156⟩ := hP j
    refine ⟨hPa.comp_of_eq (complex_analytic_lem_26 hR) (eq_zero_of_complex_lem_100 h_step_12408),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually h_step_29959).mono fun w hw => hw
    · have h_step_55675 : (fun u : ℂ => P j (auxDef_11625 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (aux_sym_7117 N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (aux_sym_7117 N j)) :=
        funext fun u => by rw [complex_eq_lem_471 h_step_12408]
      show ¬ ((fun u : ℂ => P j (auxDef_11625 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (aux_sym_7117 N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [h_step_55675]; exact hnd
    · filter_upwards [h_step_36156, h_step_51115, h_step_41736] with m hm h_step_53201 h_step_52638 x hx
      obtain ⟨hz, aux_sym_8036⟩ := hm x hx
      have h_step_21392 := eq_of_complex_lem_624 (N := N) h_step_53201 x
      refine ⟨by show P j (auxDef_11625 R (π'.arg m x)) = 0; rw [h_step_21392]; exact hz, ?_⟩
      have h_step_28935 : DifferentiableAt ℂ (P j) (auxDef_11625 R (π'.arg m x)) := by
        rw [h_step_21392]
        by_contra hd
        exact aux_sym_8036 (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (auxDef_11625 (N := N) R) (π'.arg m x) :=
        (complex_analytic_lem_26 (h_step_52638 x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (auxDef_11625 R w)) (π'.arg m x) := h_step_28935.comp _ hgd
      rw [complex_deriv_eq_of_norm_lem_5 hd]
      have hl : (fun u : ℂ => P j (auxDef_11625 R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (aux_sym_7117 N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (aux_sym_7117 N j))) :=
        funext fun u => by rw [complex_lem_338, h_step_21392]
      rw [hl, ← complex_deriv_eq_of_norm_lem_5 (by rw [← h_step_21392]; exact h_step_28935)]
      exact aux_sym_8036
  · filter_upwards [h_step_51115] with m h_step_53201
    ext y
    simp only [aux_sym_4529, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [eq_of_complex_lem_624 h_step_53201 y]

theorem aux_lem_20036 : aux_sym_2662.F.complexTendstoNhdsDef_10 := by
  intro N ℓ T S π k μ hμ
  let π₂ : aux_sym_5591 ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨aux_sym_387 π π₂, aux_lem_18435 π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => aux_eq_lem_15278 π π₂ m i⟩,
    fun h => of_norm_lem_25 h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem aux_lem_14981 : aux_sym_2662.F.complexTendstoFilterDef := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : aux_sym_5591 ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨aux_sym_387 π π₂, aux_lem_18435 π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨aux_eq_lem_9858 π π₂ i, fun m => aux_eq_lem_12161 π π₂ m i⟩⟩,
    fun h hnew => of_norm_lem_25 h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem aux_lem_4058 : aux_sym_2662.F.complexTendstoNhdsDef_7 := by
  intro ℓ π j b hb hbt
  let π₂ : aux_sym_5591 ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.aux_sym_5045 m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨aux_sym_387 π π₂, aux_lem_18435 π π₂, ⟨Fin.natAdd π.r 0, fun m => aux_eq_lem_15278 π π₂ m 0⟩,
    Fin.natAdd π.p 0, aux_eq_lem_9858 π π₂ 0, fun m => aux_eq_lem_12161 π π₂ m 0⟩


theorem eq_of_complex_tendsto_lem_2 (π : aux_sym_5591 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (aux_sym_6910 : Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0)) (m : ℕ) :
    (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).lam m = Fin.append (π.lam m) (b m) := rfl

theorem eq_of_complex_tendsto_lem_5 (π : aux_sym_5591 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (aux_sym_6910 : Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).aux_sym_344 m E j = π.aux_sym_344 m E j / b m j := by
  show π.c m j / b m j * aux_sym_2758 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * aux_sym_2758 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem tendsto_nhds_of_complex_lem_22 (π : aux_sym_5591 ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b aux_sym_10496 (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) aux_sym_10496 (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) aux_sym_10496 (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.aux_sym_4491 i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def aux_sym_9826 (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem complex_analytic_lem_25 (r p : ℕ) : AnalyticAt ℂ (aux_sym_9826 r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    complex_analytic_lem_102 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      complex_analytic_lem_102 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      complex_analytic_lem_102 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem aux_eq_zero_lem_608 (r p : ℕ) : aux_sym_9826 r p 0 = 0 := by
  ext i <;> simp [aux_sym_9826]

theorem aux_lem_20241 : aux_sym_2662.F.complexTendstoEventuallyDef_3 := by
  intro N ℓ T hT S π b hb hbt h_step_6004
  have aux_sym_6910 := tendsto_nhds_of_complex_lem_22 π b hbt
  refine ⟨aux_sym_6910, ⟨aux_sym_9826 π.r π.p, complex_analytic_lem_25 π.r π.p, aux_eq_zero_lem_608 π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).lam m (Fin.castAdd π.p i)
      rw [eq_of_complex_tendsto_lem_2, Fin.append_left]
    · show π.aux_sym_344 m E j = (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).lam m (Fin.natAdd π.r j) * (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).aux_sym_344 m E j
      rw [eq_of_complex_tendsto_lem_2, Fin.append_right, eq_of_complex_tendsto_lem_5, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), h_step_6004, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.complexTendstoNhdsDef_6 b hb aux_sym_6910).aux_sym_344 m x.2 j = π.aux_sym_344 m x.2 j / b m j from eq_of_complex_tendsto_lem_5 π b hb aux_sym_6910 m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace LinearMapComplexNs4

theorem aux_lem_29187 {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨aux_sym_9577, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨aux_sym_9577, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', h_step_38771⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, h_step_38771⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem aux_le_lem_10523 {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem nonempty_of_finset_card_lem {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end LinearMapComplexNs4

theorem aux_lem_7374 : aux_sym_2662.F.tendstoEventuallyFilterDef := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, h_step_42332⟩ := hS
  have aux_sym_5406 : Tendsto (fun m => T m ^ (η / 2)) aux_sym_10496 atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have aux_sym_398 : ∀ᶠ m in aux_sym_10496, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, aux_sym_5406.eventually_ge_atTop (Fintype.card ι : ℝ),
      h_step_42332, hcov] with m hm hn h_step_50624 aux_sym_7610
    have aux_sym_8036 : (S m).Nonempty := LinearMapComplexNs4.nonempty_of_finset_card_lem hm h_step_50624
    obtain ⟨B, hB, hc⟩ := LinearMapComplexNs4.aux_lem_29187 (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := aux_sym_7610 x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) aux_sym_8036
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, LinearMapComplexNs4.aux_le_lem_10523 hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := h_step_50624
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset aux_sym_398 ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem aux_lem_29290 : aux_sym_2662.F.tendstoEventuallyFilterDef_2 := by
  classical
  intro α T hT S η hη hS aux_sym_5928 hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ aux_sym_5928 m, x ∈ B') → (S m).Nonempty →
      B ∈ aux_sym_5928 m ∧ (S m).card ≤ (aux_sym_5928 m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ aux_sym_5928 m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := LinearMapComplexNs4.aux_lem_29187 (S m) (aux_sym_5928 m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose aux_sym_5171 hBf using hex
  have key : ∀ᶠ m in aux_sym_10496, aux_sym_5171 m ∈ aux_sym_5928 m ∧ T m ^ (η / 2) ≤ ((S m ∩ aux_sym_5171 m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm h_step_50624 aux_sym_7610
    obtain ⟨hB, hc⟩ := hBf m aux_sym_7610.2 (LinearMapComplexNs4.nonempty_of_finset_card_lem hm h_step_50624)
    refine ⟨hB, LinearMapComplexNs4.aux_le_lem_10523 hm (Nat.cast_nonneg _) aux_sym_7610.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := h_step_50624
      _ ≤ (((aux_sym_5928 m).card * (S m ∩ aux_sym_5171 m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((aux_sym_5928 m).card : ℝ) * ((S m ∩ aux_sym_5171 m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ aux_sym_5171 m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨aux_sym_5171 m, hm.1, Finset.inter_subset_right⟩⟩

end aux_sym_2662.F.LinearMapComplexNs6
