import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T]

private def IsAbsLePred104 (c : T → T → ℝ) (t₀ b : T) (i j : G) : ℝ := coreArithmeticDef_2782 c b (i • t₀) (j • t₀)

private lemma abs_le_lem_128 {c : T → T → ℝ} (hc : AbsStruct70 c) (t₀ b : T) (i j : G) :
    |IsAbsLePred104 c t₀ b i j| ≤ 1 :=
  (hc.bound _ _ _).trans (by norm_num)

private lemma core_arithmetic_eq_lem_7664 {c : T → T → ℝ} (hc : AbsStruct70 c) (t₀ b : T) (i j : G) :
    IsAbsLePred104 c t₀ b i j = -IsAbsLePred104 c t₀ b j i := by
  simp only [IsAbsLePred104, coreArithmeticDef_2782]
  rw [hc.anti b (i • t₀), hc.anti (i • t₀) (j • t₀), hc.anti (j • t₀) b]
  ring

private lemma core_arithmetic_prop_lem_1344 {c : T → T → ℝ} (hc : AbsStruct70 c) (t₀ b : T) :
    IsNormAbsSumEqZeroPred (IsAbsLePred104 (G := G) c t₀ b) := by
  intro k x v core_arithmetic_eq_lem_15176
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, core_arithmetic_eq_lem_15176, Complex.zero_re]
  have core_arithmetic_eq_of_has_deriv_lem : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, core_arithmetic_eq_lem_15176, Complex.zero_im]
  have e1 : ∑ i, ∑ j, c b (x i • t₀) * (v i).re * (v j).im = 0 := by
    simp [← Finset.mul_sum, core_arithmetic_eq_of_has_deriv_lem]
  have e2 : ∑ i, ∑ j, c (x j • t₀) b * (v i).re * (v j).im = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, core_arithmetic_eq_of_has_deriv_lem_2]
  have key : ∑ i, ∑ j, IsAbsLePred104 c t₀ b (x i) (x j) * (v i).re * (v j).im =
      ∑ i, ∑ j, c (x i • t₀) (x j • t₀) * (v i).re * (v j).im := by
    simp only [IsAbsLePred104, coreArithmeticDef_2782, add_mul, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
  rw [key]
  exact hc.measurable_det_deriv_subset_lem k (fun i => x i • t₀) v core_arithmetic_eq_lem_15176

private lemma core_arithmetic_eq_lem_13952 {c : T → T → ℝ} (hc : AbsStruct70 c) (t₀ b b' : T) (i j : G) :
    IsAbsLePred104 c t₀ b i j + (c (j • t₀) b' - c (j • t₀) b) - (c (i • t₀) b' - c (i • t₀) b) =
      IsAbsLePred104 c t₀ b' i j := by
  simp only [IsAbsLePred104, coreArithmeticDef_2782]
  rw [hc.anti b (i • t₀), hc.anti b' (i • t₀)]
  ring

private lemma core_arithmetic_eq_lem_8440 {c : T → T → ℝ} (supp_deg_mem_lem : ∀ (g : G) s t, c (g • s) (g • t) = c s t)
    (t₀ b : T) (g i j : G) : IsAbsLePred104 c t₀ b (g * i) (g * j) = IsAbsLePred104 c t₀ (g⁻¹ • b) i j := by
  have h1 := supp_deg_mem_lem g (g⁻¹ • b) (i • t₀)
  have h2 := supp_deg_mem_lem g (j • t₀) (g⁻¹ • b)
  rw [smul_inv_smul] at h1 h2
  simp only [IsAbsLePred104, coreArithmeticDef_2782, mul_smul, h1, h2, supp_deg_mem_lem]

private lemma deriv_eq_lem_360 {f f' : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] f') : derivDef_38 f t = derivDef_38 f' t := by
  simp only [derivDef_38, h.fderiv.fderiv_eq]

private lemma deriv_sum_mem_lem_8 {a a' : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : a =ᶠ[𝓝 t] a') :
    derivDef_116 a t = derivDef_116 a' t := by
  simp only [derivDef_116, h.fderiv_eq]

section Data
variable {C : MatrixLinearNs626 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}

private lemma core_arithmetic_exists_lem_1096 (hL : MvpolyPolyConvexStruct) (hD : IsMatrixLinearExistsPred468 G C π c s L) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : MatrixStruct46 (C.pull π) O τ) :
    ComplexAnalyticStruct8 O (fun (g : G) t => s (g⁻¹ • τ t)) ∧ (∀ t ∈ O, ∃ g : G, s (g⁻¹ • τ t) ≠ 0) ∧
      ∀ t ∈ O, matrix_linear_eq_lem_60 π s (π (τ t)) = normSumDef_10 (fun (g : G) t => s (g⁻¹ • τ t)) t := by
  obtain ⟨-, -, -, -, h⟩ := hL X Z G C π hD.MatrixLinearNs2798 hD.principal
  obtain ⟨-, -, -, sumDef_588⟩ := h O τ hτ
  obtain ⟨hF, hsum⟩ := sumDef_588 s L hD.sum_le_lem_116 hD.cont
  refine ⟨hF, fun t ht => ?_, hsum⟩
  obtain ⟨h_step_hyp_61992, hp⟩ := hτ.2.2 t ht
  obtain ⟨z, hz, hs⟩ := hD.alive (IsConvexMeasureExistsPred2 t) (π (τ t)) ⟨h_step_hyp_61992, hp⟩
  obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z h_step_hyp_61992 hz
  exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩

omit [TopologicalSpace X] in
private lemma core_arithmetic_eq_lem_14100 {O : Set ℂ} {τ : ℂ → Z} (hτ : MatrixStruct46 (C.pull π) O τ) {t : ℂ} (ht : t ∈ O) :
    C.p (π (τ t)) 0 = t :=
  congrFun (hτ.2.2 t ht).2 0

variable {t₀ : T} {u : Z → T → ℝ}

private lemma core_arithmetic_eq_lem_13078 (hL : MvpolyPolyConvexStruct) (hC : HasSumLogNormStruct) (hD : IsMatrixLinearExistsPred468 G C π c s L)
    (hU : IsAbelianHeightsPropPred28 G C π c s t₀ u) (z : Z) (b b' : T) (m : ℝ) (hz : π z ∈ C.Ω)
    (hm : ∀ t, c t b' = c t b + m) : u z b' = u z b + m := by
  obtain ⟨-, -, -, hex, -⟩ := hL X Z G C π hD.MatrixLinearNs2798 hD.principal
  obtain ⟨O, τ, hτ, hO, h_eq_hyp_4402⟩ := hex z hz
  generalize C.p (π z) 0 = t at hO h_eq_hyp_4402
  subst h_eq_hyp_4402
  obtain ⟨hF, coeff_ne_zero_of_val_lem, h_le_hyp_7034⟩ := core_arithmetic_exists_lem_1096 hL hD hτ
  have h1 := ((hC G O _ hF coeff_ne_zero_of_val_lem).2.1 t hO).tsum_eq
  have hp : ∀ g : G, ‖s (g⁻¹ • τ t)‖ ^ 2 / matrix_linear_eq_lem_60 π s (π (τ t)) =
      normDef_24 (fun (g : G) t => s (g⁻¹ • τ t)) t g := by
    intro g
    rw [h_le_hyp_7034 t hO]
    rfl
  have hsub := hU.sub (τ t) b b' hz
  simp only [hm, add_sub_cancel_left, hp, tsum_mul_left, h1, mul_one] at hsub
  linarith

private def coreArithmeticDef_2114 (c : T → T → ℝ) (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) (τ : ℂ → Z) (b : T)
    (t : ℂ) : ℂ →L[ℝ] ℝ :=
  derivSumDef (IsAbsLePred104 (G := G) c t₀ b) (normDef_24 fun (g : G) t => s (g⁻¹ • τ t)) t -
    fderiv ℝ (fun w => u (τ w) b) t

private lemma core_arithmetic_prop_lem_1052 (hL : MvpolyPolyConvexStruct) (hC : HasSumLogNormStruct) (hD : IsMatrixLinearExistsPred468 G C π c s L)
    (hU : IsAbelianHeightsPropPred28 G C π c s t₀ u) {O : Set ℂ} {τ : ℂ → Z} (hτ : MatrixStruct46 (C.pull π) O τ) {t : ℂ}
    (ht : t ∈ O) (b b' : T) : coreArithmeticDef_2114 (G := G) c s t₀ u τ b' t = coreArithmeticDef_2114 (G := G) c s t₀ u τ b t := by
  obtain ⟨hF, coeff_ne_zero_of_val_lem, h_le_hyp_7034⟩ := core_arithmetic_exists_lem_1096 hL hD hτ
  set κ : G → ℝ := fun g => c (g • t₀) b' - c (g • t₀) b
  have hκ : ∀ g, |κ g| ≤ 1 / 2 + |c b' b| := by
    intro g
    have h1 := hD.val_fld_2056.bound (g • t₀) b' b
    have h2 : κ g = coreArithmeticDef_2782 c (g • t₀) b' b - c b' b := by
      simp only [κ, coreArithmeticDef_2782]
      rw [hD.val_fld_2056.anti b (g • t₀)]
      ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨-, -, -, hconn⟩ := hC G O _ hF coeff_ne_zero_of_val_lem
  have hg := ((hconn _ (abs_le_lem_128 hD.val_fld_2056 t₀ b)).2 t ht).2.1 κ _ hκ
  have h_step_hyp_30152 : (fun i j => IsAbsLePred104 c t₀ b i j + κ j - κ i) = IsAbsLePred104 c t₀ b' := by
    funext i j
    exact core_arithmetic_eq_lem_13952 hD.val_fld_2056 t₀ b b' i j
  rw [h_step_hyp_30152] at hg
  have h_eq_hyp_8354 : integrable_integral_eq_of_tendsto_lem κ (normDef_24 fun (g : G) t => s (g⁻¹ • τ t)) =ᶠ[𝓝 t] fun w => u (τ w) b' - u (τ w) b := by
    filter_upwards [hτ.1.mem_nhds ht] with w hw
    rw [hU.sub (τ w) b b' (hτ.2.2 w hw).1, h_le_hyp_7034 w hw]
    rfl
  have hdu : ∀ b, DifferentiableAt ℝ (fun w => u (τ w) b) t := fun b =>
    ((hU.smooth O τ b hτ).differentiableOn (by norm_num)).differentiableAt (hτ.1.mem_nhds ht)
  simp only [coreArithmeticDef_2114]
  rw [hg, h_eq_hyp_8354.fderiv_eq, fderiv_fun_sub (hdu b') (hdu b)]
  abel

private lemma core_arithmetic_prop_lem_2760 (hD : IsMatrixLinearExistsPred468 G C π c s L) (hU : IsAbelianHeightsPropPred28 G C π c s t₀ u) {O : Set ℂ}
    {τ τ' : ℂ → Z} (hτ : MatrixStruct46 (C.pull π) O τ) {g : G} {t : ℂ} (ht : t ∈ O)
    (h : ∀ᶠ w in 𝓝 t, τ' w = g • τ w) (b : T) :
    coreArithmeticDef_2114 (G := G) c s t₀ u τ' b t = coreArithmeticDef_2114 (G := G) c s t₀ u τ (g⁻¹ • b) t := by
  have hf : ∀ w, τ' w = g • τ w → ∀ k : G, s (k⁻¹ • τ' w) = s ((g⁻¹ * k)⁻¹ • τ w) := by
    intro w hw k
    rw [hw, mul_inv_rev, inv_inv, mul_smul]
  have hp : ∀ w, τ' w = g • τ w → ∀ k : G, normDef_24 (fun (k : G) t => s (k⁻¹ • τ' t)) w k =
      normDef_24 (fun (k : G) t => s (k⁻¹ • τ t)) w (g⁻¹ * k) := by
    intro w hw k
    simp only [normDef_24, normSumDef_10, hf w hw]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖s (k⁻¹ • τ w)‖ ^ 2)
  have hconn : derivSumDef (IsAbsLePred104 c t₀ b) (normDef_24 fun (k : G) t => s (k⁻¹ • τ' t)) t =
      derivSumDef (IsAbsLePred104 c t₀ (g⁻¹ • b)) (normDef_24 fun (k : G) t => s (k⁻¹ • τ t)) t := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h] with w hw
    simp only [hp t h.self_of_nhds, hp w hw]
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [core_arithmetic_eq_lem_8440 hD.matrix_eq_lem_1508]
  have hu : (fun w => u (τ' w) b) =ᶠ[𝓝 t] fun w => u (τ w) (g⁻¹ • b) := by
    filter_upwards [h, hτ.1.mem_nhds ht] with w hw h_ideal_mem_hyp_32
    have := hU.inv g (τ w) (g⁻¹ • b) (hτ.2.2 w h_ideal_mem_hyp_32).1
    rwa [smul_inv_smul, ← hw] at this
  simp only [coreArithmeticDef_2114, hconn, hu.fderiv_eq]

end Data

theorem core_arithmetic_eq_lem_7134 : IsCoreArithmeticEqPred2634 := by
  intro hL hC X Z G T _ _ _ _ _ C π c s L t₀ u hD hU
  classical
  let w : X → ℝ := fun x => Real.log (matrix_linear_eq_lem_60 π s x)
  let ConvexMeasureNs1108 : X → (ℂ → Z) → Prop := fun x τ =>
    ∃ O, MatrixStruct46 (C.pull π) O τ ∧ C.p x 0 ∈ O ∧ π (τ (C.p x 0)) = x
  let μ : X → ℝ := fun x =>
    if h : ∃ τ, ConvexMeasureNs1108 x τ then derivDef_38 (fun t => w (π (h.choose t))) (C.p x 0) else 0
  let a : X → ℂ →L[ℝ] ℝ := fun x =>
    if h : ∃ τ, ConvexMeasureNs1108 x τ then coreArithmeticDef_2114 (G := G) c s t₀ u h.choose t₀ (C.p x 0) else 0
  have key : ∀ O τ, MatrixStruct46 (C.pull π) O τ → ∀ t ∈ O,
      μ (π (τ t)) = derivDef_38 (fun t => w (π (τ t))) t ∧ a (π (τ t)) = coreArithmeticDef_2114 (G := G) c s t₀ u τ t₀ t := by
    intro O τ hτ t ht
    have hx := core_arithmetic_eq_lem_14100 hτ ht
    have h : ∃ τ', ConvexMeasureNs1108 (π (τ t)) τ' := ⟨τ, O, hτ, by rw [hx]; exact ht, by rw [hx]⟩
    obtain ⟨O', hτ', ht', hπ⟩ := h.choose_spec
    rw [hx] at ht' hπ
    obtain ⟨-, -, -, -, h_eq_hyp_1154⟩ := hL X Z G C π hD.MatrixLinearNs2798 hD.principal
    obtain ⟨g, hg⟩ := ((h_eq_hyp_1154 O' _ hτ').2.2.1 O τ t hτ ht' ht hπ.symm)
    refine ⟨?_, ?_⟩
    · simp only [μ, h, ↓reduceDIte, hx]
      refine deriv_eq_lem_360 ?_
      filter_upwards [hg] with v core_arithmetic_eq_lem_15176
      rw [core_arithmetic_eq_lem_15176, hD.principal.inv]
    · simp only [a, h, ↓reduceDIte, hx]
      rw [core_arithmetic_prop_lem_2760 hD hU hτ' ht' hg, core_arithmetic_prop_lem_1052 hL hC hD hU hτ' ht' t₀ (g⁻¹ • t₀)]
  refine ⟨μ, a, hU.inv, fun z b b' m hz hm => core_arithmetic_eq_lem_13078 hL hC hD hU z b b' m hz hm,
    fun O τ hτ => ?_⟩
  obtain ⟨hF, coeff_ne_zero_of_val_lem, h_le_hyp_7034⟩ := core_arithmetic_exists_lem_1096 hL hD hτ
  obtain ⟨diff_on_diff_exists_lem_8, -, -, hconn⟩ := hC G O _ hF coeff_ne_zero_of_val_lem
  set p := normDef_24 fun (g : G) t => s (g⁻¹ • τ t)
  have hw : EqOn (fun t => w (π (τ t))) (fun t => Real.log (normSumDef_10 (fun (g : G) t => s (g⁻¹ • τ t)) t)) O :=
    fun t ht => by simp only [w, h_le_hyp_7034 t ht]
  have hu : ∀ b, ContDiffOn ℝ 2 (fun t => u (τ t) b) O := fun b => hU.smooth O τ b hτ
  have hc0 := hconn _ (abs_le_lem_128 hD.val_fld_2056 t₀ t₀)
  have sumDef_264 : ContDiffOn ℝ 1 (coreArithmeticDef_2114 (G := G) c s t₀ u τ t₀) O :=
    hc0.1.sub ((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num))
  refine ⟨diff_on_diff_exists_lem_8.congr hw, sumDef_264.congr fun t ht => (key O τ hτ t ht).2,
    fun b => (hu b).of_le (by norm_num), fun t ht => ⟨(key O τ hτ t ht).1, ?_, fun b => ?_⟩⟩
  · have h_deriv_sum_hyp_4 : derivDef_38 (fun t => w (π (τ t))) t = derivDef_38 (fun t => Real.log (normSumDef_10 (fun (g : G) t => s (g⁻¹ • τ t)) t)) t :=
      deriv_eq_lem_360 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))
    have ha : derivDef_116 (fun t => a (π (τ t))) t = derivDef_116 (coreArithmeticDef_2114 (G := G) c s t₀ u τ t₀) t :=
      deriv_sum_mem_lem_8 (Filter.eventuallyEq_of_mem (hτ.1.mem_nhds ht) fun v core_arithmetic_eq_lem_15176 => (key O τ hτ v core_arithmetic_eq_lem_15176).2)
    have hA : DifferentiableAt ℝ (derivSumDef (IsAbsLePred104 (G := G) c t₀ t₀) p) t :=
      (hc0.1.differentiableOn one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hB : DifferentiableAt ℝ (fderiv ℝ fun w => u (τ w) t₀) t :=
      (((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hsymm := ((hu t₀).contDiffAt (hτ.1.mem_nhds ht)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have h_step_hyp_45394 : derivDef_116 (coreArithmeticDef_2114 (G := G) c s t₀ u τ t₀) t = derivDef_116 (derivSumDef (IsAbsLePred104 (G := G) c t₀ t₀) p) t := by
      have : coreArithmeticDef_2114 (G := G) c s t₀ u τ t₀ = fun v => derivSumDef (IsAbsLePred104 (G := G) c t₀ t₀) p v -
          fderiv ℝ (fun w => u (τ w) t₀) v := rfl
      rw [this, derivDef_116, fderiv_fun_sub hA hB]
      simp only [sub_apply, derivDef_116, hsymm 1 Complex.I]
      ring
    rw [(key O τ hτ t ht).1, ha, h_step_hyp_45394, h_deriv_sum_hyp_4]
    exact ((hc0.2 t ht).2.2 (core_arithmetic_eq_lem_7664 hD.val_fld_2056 t₀ t₀) (core_arithmetic_prop_lem_1344 hD.val_fld_2056 t₀ t₀))
  · rw [(key O τ hτ t ht).1, (key O τ hτ t ht).2, ← core_arithmetic_prop_lem_1052 hL hC hD hU hτ ht t₀ b,
      deriv_eq_lem_360 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))]
    have := ((hconn _ (abs_le_lem_128 hD.val_fld_2056 t₀ b)).2 t ht).1
    simpa [coreArithmeticDef_2114] using this

end Arithmetic2.MilnorWood.Order
