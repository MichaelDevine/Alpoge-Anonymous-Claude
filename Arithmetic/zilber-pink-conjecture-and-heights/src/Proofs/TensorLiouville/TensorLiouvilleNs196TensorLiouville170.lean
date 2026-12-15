import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.TensorLiouvilleNs196

noncomputable section

open Filter Topology

theorem tensor_liouville_prop_lem_170 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (matrix_linear_le_lem_250 : ∀ x y, f (x + y) = f x + f y) (supp_deg_mem_lem : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := matrix_linear_le_lem_250, map_smul' := fun c y => supp_deg_mem_lem c y } : E →ₗ[ℂ] F)).analyticAt x

theorem deriv_eq_of_diff_lem_52 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem tensor_liouville_eventually_of_tendsto_lem_4 {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem norm_eventually_lem_28 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in PolynomialRingsNs2228, ‖π.lam m‖ < ε := by
  have := π.tendsto_eventually_lem_16.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem norm_lt_of_tendsto_lem_2 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ}
    (hA : ConvexMeasureNs1540 T π S) {ε : ℝ} (hε : 0 < ε) : ArtinGaloisNs2186 S (fun m x => ‖π.nu_2 m x.2‖ < ε) := by
  filter_upwards [hA 1, tensor_liouville_eventually_of_tendsto_lem_4 hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem cont_eq_lem_192 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold ConvexMeasureNs1122.arg ConvexMeasureNs1122.nu_2 complexAnalyticDef_42
  fun_prop

def tensorLiouvilleDef_160 {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem tensor_liouville_prop_lem_42 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (tensorLiouvilleDef_160 R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem tensor_liouville_eq_lem_608 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (h_step_hyp_14068 : R 0 = 0)
    (v : Fin N → ℂ) : tensorLiouvilleDef_160 R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have h_step_hyp_49946 : R (0, 0) = 0 := h_step_hyp_14068
  simp [tensorLiouvilleDef_160, h_step_hyp_49946]

theorem tensor_liouville_prop_lem_144 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (h_step_hyp_14068 : R 0 = 0) :
    tensorLiouvilleDef_160 (N := N) R 0 = 0 := by
  exact tensor_liouville_eq_lem_608 (N := N) h_step_hyp_14068 0

theorem tensor_liouville_eq_lem_844 {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    tensorLiouvilleDef_160 R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      tensorLiouvilleDef_160 R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [tensorLiouvilleDef_160]

theorem tensor_liouville_eq_lem_562 {N ℓ : ℕ} {π' π : ConvexMeasureNs1122 ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.nu_2 m E) = R (π'.lam m, π'.nu_2 m E)) (y : X N ℓ) :
    tensorLiouvilleDef_160 R (π'.arg m y) = π.arg m y := by
  simp only [tensorLiouvilleDef_160, ConvexMeasureNs1122.arg]
  rw [← hm y.2]

def matrix_linear_exists_lem_20 {ℓ : ℕ} (π₁ π₂ : ConvexMeasureNs1122 ℓ) : ConvexMeasureNs1122 ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  coprime_ne_zero_lem_8 m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.coprime_ne_zero_lem_8 m i
    · rw [Fin.append_right]; exact π₂.coprime_ne_zero_lem_8 m i
  tendsto_eventually_lem_16 := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) PolynomialRingsNs2228 (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.tendsto_eventually_lem_16 i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.tendsto_eventually_lem_16 i

variable {ℓ : ℕ}

theorem tensor_liouville_eq_lem_372 (π₁ π₂ : ConvexMeasureNs1122 ℓ) (m : ℕ) (i : Fin π₁.r) :
    (matrix_linear_exists_lem_20 π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem tensor_liouville_eq_lem_882 (π₁ π₂ : ConvexMeasureNs1122 ℓ) (m : ℕ) (i : Fin π₂.r) :
    (matrix_linear_exists_lem_20 π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem tensor_liouville_eq_lem_716 (π₁ π₂ : ConvexMeasureNs1122 ℓ) (m : ℕ) (i : Fin π₂.p) :
    (matrix_linear_exists_lem_20 π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem tensor_liouville_eq_lem_580 (π₁ π₂ : ConvexMeasureNs1122 ℓ) (i : Fin π₂.p) :
    (matrix_linear_exists_lem_20 π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem tensor_liouville_eq_lem_188 (π₁ π₂ : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (matrix_linear_exists_lem_20 π₁ π₂).nu_2 m E (Fin.castAdd π₂.p j) = π₁.nu_2 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      complexAnalyticDef_42 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem tensor_liouville_eq_lem_618 (π₁ π₂ : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (matrix_linear_exists_lem_20 π₁ π₂).nu_2 m E (Fin.natAdd π₁.p j) = π₂.nu_2 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      complexAnalyticDef_42 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem tensor_liouville_eq_lem_536 (π₁ π₂ : ConvexMeasureNs1122 ℓ) : CoreArithmeticLawsNs (matrix_linear_exists_lem_20 π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    tensor_liouville_prop_lem_170 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (tensor_liouville_eq_lem_372 π₁ π₂ m i).symm)
    (funext fun j => (tensor_liouville_eq_lem_188 π₁ π₂ m E j).symm)

theorem tensor_liouville_eq_lem_766 (π₁ π₂ : ConvexMeasureNs1122 ℓ) : CoreArithmeticLawsNs (matrix_linear_exists_lem_20 π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    tensor_liouville_prop_lem_170 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (tensor_liouville_eq_lem_882 π₁ π₂ m i).symm)
    (funext fun j => (tensor_liouville_eq_lem_618 π₁ π₂ m E j).symm)

theorem tensor_liouville_prop_of_norm_lem_2 {N : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} {π₁ π₂ : ConvexMeasureNs1122 ℓ} (h₁ : ConvexMeasureNs1540 T π₁ S)
    (h₂ : ∀ C : ℝ, ArtinGaloisNs2186 S (fun m x => ∀ j, ‖π₂.nu_2 m x.2 j‖ ≤ T m ^ (-C))) :
    ConvexMeasureNs1540 T (matrix_linear_exists_lem_20 π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(matrix_linear_exists_lem_20 π₁ π₂).nu_2 m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [tensor_liouville_eq_lem_188]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [tensor_liouville_eq_lem_618]; exact hm₂ x hx i

theorem tensor_liouville_eq_lem_488 : TensorLiouvilleNs66.F.IsTendstoEventuallyPred4 := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, h_step_hyp_23666⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_step_hyp_15360⟩ := hB
  filter_upwards [norm_eventually_lem_28 π hε, norm_lt_of_tendsto_lem_2 hT hA hε, tensor_liouville_eventually_of_tendsto_lem_4 hT hη hε, h_step_hyp_15360]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.nu_2 m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((cont_eq_lem_192 π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => h_step_hyp_23666 _ hy

theorem tensor_liouville_eq_lem_364 : TensorLiouvilleNs66.F.IsComplexAnalyticEqPred278 := TensorLiouvilleNs66.F.complex_analytic_eq_lem_714

theorem tensor_liouville_eq_lem_308 : TensorLiouvilleNs66.F.IsComplexAnalyticExistsPred78 := by
  intro N ℓ T S π₁ π₂
  refine ⟨matrix_linear_exists_lem_20 π₁ π₂, tensor_liouville_eq_lem_536 π₁ π₂, tensor_liouville_eq_lem_766 π₁ π₂, fun h₁ h₂ => tensor_liouville_prop_of_norm_lem_2 h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem tensor_liouville_eq_lem_890 : TensorLiouvilleNs66.F.IsComplexAnalyticExistsPred42 := by
  intro N ℓ S π' π Φ f ⟨R, hR, h_step_hyp_14068, h_le_hyp_14146⟩ ⟨hΦ, γ, hγ, h_mem_hyp_1824⟩
  refine ⟨fun w => Φ (tensorLiouvilleDef_160 R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (tensor_liouville_prop_lem_42 hR) (tensor_liouville_prop_lem_144 h_step_hyp_14068)
  · filter_upwards [h_mem_hyp_1824, h_le_hyp_14146] with m hm h_abs_hyp_162 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, tensor_liouville_eq_lem_562 h_abs_hyp_162 y]

theorem tensor_liouville_eventually_lem_16 : TensorLiouvilleNs66.F.IsTendstoEventuallyPred10 := by
  intro N ℓ T hT S s π' π A P ⟨hsN, h_step_hyp_14174, hP⟩ ⟨R, hR, h_step_hyp_14068, h_le_hyp_14146⟩ hA'
  have h_step_hyp_27608 : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, h_le_hyp_6302⟩ := Metric.eventually_nhds_iff_ball.1 h_step_hyp_27608
  have h_step_hyp_47216 : ArtinGaloisNs2186 S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.nu_2 m x.2)) := by
    filter_upwards [norm_eventually_lem_28 π' hε, norm_lt_of_tendsto_lem_2 hT hA' hε] with m h1 h2 x hx
    apply h_le_hyp_6302
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (tensorLiouvilleDef_160 (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (tensor_liouville_prop_lem_42 (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [tensor_liouville_prop_lem_144 h_step_hyp_14068] at this
  refine ⟨fun j w => P j (tensorLiouvilleDef_160 R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, h_step_hyp_33998, hnd, h_step_hyp_40940⟩ := hP j
    refine ⟨hPa.comp_of_eq (tensor_liouville_prop_lem_42 hR) (tensor_liouville_prop_lem_144 h_step_hyp_14068),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually h_step_hyp_33998).mono fun w hw => hw
    · have h_eq_hyp_9734 : (fun u : ℂ => P j (tensorLiouvilleDef_160 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (coreArithmeticDef_1900 N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (coreArithmeticDef_1900 N j)) :=
        funext fun u => by rw [tensor_liouville_eq_lem_608 h_step_hyp_14068]
      show ¬ ((fun u : ℂ => P j (tensorLiouvilleDef_160 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (coreArithmeticDef_1900 N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [h_eq_hyp_9734]; exact hnd
    · filter_upwards [h_step_hyp_40940, h_le_hyp_14146, h_step_hyp_47216] with m hm h_abs_hyp_162 h_le_hyp_14552 x hx
      obtain ⟨hz, coeff_ne_zero_of_val_lem⟩ := hm x hx
      have h_step_hyp_24144 := tensor_liouville_eq_lem_562 (N := N) h_abs_hyp_162 x
      refine ⟨by show P j (tensorLiouvilleDef_160 R (π'.arg m x)) = 0; rw [h_step_hyp_24144]; exact hz, ?_⟩
      have h_eq_hyp_4996 : DifferentiableAt ℂ (P j) (tensorLiouvilleDef_160 R (π'.arg m x)) := by
        rw [h_step_hyp_24144]
        by_contra hd
        exact coeff_ne_zero_of_val_lem (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (tensorLiouvilleDef_160 (N := N) R) (π'.arg m x) :=
        (tensor_liouville_prop_lem_42 (h_le_hyp_14552 x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (tensorLiouvilleDef_160 R w)) (π'.arg m x) := h_eq_hyp_4996.comp _ hgd
      rw [deriv_eq_of_diff_lem_52 hd]
      have hl : (fun u : ℂ => P j (tensorLiouvilleDef_160 R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (coreArithmeticDef_1900 N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (coreArithmeticDef_1900 N j))) :=
        funext fun u => by rw [tensor_liouville_eq_lem_844, h_step_hyp_24144]
      rw [hl, ← deriv_eq_of_diff_lem_52 (by rw [← h_step_hyp_24144]; exact h_eq_hyp_4996)]
      exact coeff_ne_zero_of_val_lem
  · filter_upwards [h_le_hyp_14146] with m h_abs_hyp_162
    ext y
    simp only [PolynomialRingsNs988, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [tensor_liouville_eq_lem_562 h_abs_hyp_162 y]

theorem tensor_liouville_eq_lem_588 : TensorLiouvilleNs66.F.IsTendstoExistsPred14 := by
  intro N ℓ T S π k μ hμ
  let π₂ : ConvexMeasureNs1122 ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨matrix_linear_exists_lem_20 π π₂, tensor_liouville_eq_lem_536 π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => tensor_liouville_eq_lem_882 π π₂ m i⟩,
    fun h => tensor_liouville_prop_of_norm_lem_2 h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem tensor_liouville_eq_lem_438 : TensorLiouvilleNs66.F.IsTendstoNormSumExistsPred := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : ConvexMeasureNs1122 ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨matrix_linear_exists_lem_20 π π₂, tensor_liouville_eq_lem_536 π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨tensor_liouville_eq_lem_580 π π₂ i, fun m => tensor_liouville_eq_lem_716 π π₂ m i⟩⟩,
    fun h hnew => tensor_liouville_prop_of_norm_lem_2 h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem tensor_liouville_eq_lem_124 : TensorLiouvilleNs66.F.IsTendstoExistsPred8 := by
  intro ℓ π j b hb hbt
  let π₂ : ConvexMeasureNs1122 ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.coprime_ne_zero_lem_8 m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨matrix_linear_exists_lem_20 π π₂, tensor_liouville_eq_lem_536 π π₂, ⟨Fin.natAdd π.r 0, fun m => tensor_liouville_eq_lem_882 π π₂ m 0⟩,
    Fin.natAdd π.p 0, tensor_liouville_eq_lem_580 π π₂ 0, fun m => tensor_liouville_eq_lem_716 π π₂ m 0⟩


theorem tensor_liouville_eq_of_tendsto_lem_22 (π : ConvexMeasureNs1122 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (val_fld_4140 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0)) (m : ℕ) :
    (π.tendstoDef_20 b hb val_fld_4140).lam m = Fin.append (π.lam m) (b m) := rfl

theorem tensor_liouville_eq_of_tendsto_lem_28 (π : ConvexMeasureNs1122 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (val_fld_4140 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.tendstoDef_20 b hb val_fld_4140).nu_2 m E j = π.nu_2 m E j / b m j := by
  show π.c m j / b m j * complexAnalyticDef_42 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * complexAnalyticDef_42 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem tendsto_eq_lem_612 (π : ConvexMeasureNs1122 ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b PolynomialRingsNs2228 (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) PolynomialRingsNs2228 (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) PolynomialRingsNs2228 (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.tendsto_eventually_lem_16 i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def tensorLiouvilleDef_168 (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem tensor_liouville_eq_lem_136 (r p : ℕ) : AnalyticAt ℂ (tensorLiouvilleDef_168 r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    tensor_liouville_prop_lem_170 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      tensor_liouville_prop_lem_170 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      tensor_liouville_prop_lem_170 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem tensor_liouville_eq_zero_lem_24 (r p : ℕ) : tensorLiouvilleDef_168 r p 0 = 0 := by
  ext i <;> simp [tensorLiouvilleDef_168]

theorem tensor_liouville_eq_lem_596 : TensorLiouvilleNs66.F.IsTendstoNormEventuallyPred2 := by
  intro N ℓ T hT S π b hb hbt h_step_hyp_6868
  have val_fld_4140 := tendsto_eq_lem_612 π b hbt
  refine ⟨val_fld_4140, ⟨tensorLiouvilleDef_168 π.r π.p, tensor_liouville_eq_lem_136 π.r π.p, tensor_liouville_eq_zero_lem_24 π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.tendstoDef_20 b hb val_fld_4140).lam m (Fin.castAdd π.p i)
      rw [tensor_liouville_eq_of_tendsto_lem_22, Fin.append_left]
    · show π.nu_2 m E j = (π.tendstoDef_20 b hb val_fld_4140).lam m (Fin.natAdd π.r j) * (π.tendstoDef_20 b hb val_fld_4140).nu_2 m E j
      rw [tensor_liouville_eq_of_tendsto_lem_22, Fin.append_right, tensor_liouville_eq_of_tendsto_lem_28, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), h_step_hyp_6868, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.tendstoDef_20 b hb val_fld_4140).nu_2 m x.2 j = π.nu_2 m x.2 j / b m j from tensor_liouville_eq_of_tendsto_lem_28 π b hb val_fld_4140 m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace TensorLiouvilleNs112

theorem card_exists_lem_108 {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨constantZero, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨constantZero, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', h_mem_hyp_2998⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, h_mem_hyp_2998⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem tensor_liouville_le_lem_276 {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem tensor_liouville_nonempty_of_card_lem {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end TensorLiouvilleNs112

theorem tensor_liouville_eq_lem_214 : TensorLiouvilleNs66.F.TendstoStruct4 := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, h_le_hyp_11780⟩ := hS
  have deriv_coeff_nat_deg_le_lem_6 : Tendsto (fun m => T m ^ (η / 2)) PolynomialRingsNs2228 atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in PolynomialRingsNs2228, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, deriv_coeff_nat_deg_le_lem_6.eventually_ge_atTop (Fintype.card ι : ℝ),
      h_le_hyp_11780, hcov] with m hm hn h_step_hyp_57186 abs_eq_lem_1044
    have coeff_ne_zero_of_val_lem : (S m).Nonempty := TensorLiouvilleNs112.tensor_liouville_nonempty_of_card_lem hm h_step_hyp_57186
    obtain ⟨B, hB, hc⟩ := TensorLiouvilleNs112.card_exists_lem_108 (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := abs_eq_lem_1044 x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) coeff_ne_zero_of_val_lem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, TensorLiouvilleNs112.tensor_liouville_le_lem_276 hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := h_step_hyp_57186
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset matrix_linear_eq_of_mvpoly_poly_lem_12 ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem card_exists_lem_110 : TensorLiouvilleNs66.F.TendstoCardStruct := by
  classical
  intro α T hT S η hη hS polynomial_rings_iff_lem_290 hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ polynomial_rings_iff_lem_290 m, x ∈ B') → (S m).Nonempty →
      B ∈ polynomial_rings_iff_lem_290 m ∧ (S m).card ≤ (polynomial_rings_iff_lem_290 m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ polynomial_rings_iff_lem_290 m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := TensorLiouvilleNs112.card_exists_lem_108 (S m) (polynomial_rings_iff_lem_290 m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose ArtinGaloisNs1484 hBf using hex
  have key : ∀ᶠ m in PolynomialRingsNs2228, ArtinGaloisNs1484 m ∈ polynomial_rings_iff_lem_290 m ∧ T m ^ (η / 2) ≤ ((S m ∩ ArtinGaloisNs1484 m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm h_step_hyp_57186 abs_eq_lem_1044
    obtain ⟨hB, hc⟩ := hBf m abs_eq_lem_1044.2 (TensorLiouvilleNs112.tensor_liouville_nonempty_of_card_lem hm h_step_hyp_57186)
    refine ⟨hB, TensorLiouvilleNs112.tensor_liouville_le_lem_276 hm (Nat.cast_nonneg _) abs_eq_lem_1044.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := h_step_hyp_57186
      _ ≤ (((polynomial_rings_iff_lem_290 m).card * (S m ∩ ArtinGaloisNs1484 m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((polynomial_rings_iff_lem_290 m).card : ℝ) * ((S m ∩ ArtinGaloisNs1484 m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ ArtinGaloisNs1484 m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨ArtinGaloisNs1484 m, hm.1, Finset.inter_subset_right⟩⟩

end TensorLiouvilleNs66.F.TensorLiouvilleNs196
