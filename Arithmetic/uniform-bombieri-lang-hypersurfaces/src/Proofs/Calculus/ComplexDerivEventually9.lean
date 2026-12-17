import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T]

private def auxDef_7873 (c : T → T → ℝ) (t₀ b : T) (i j : G) : ℝ := aux_sym_10413 c b (i • t₀) (j • t₀)

private lemma aux_le_lem_576 {c : T → T → ℝ} (hc : AuxStruct220 c) (t₀ b : T) (i j : G) :
    |auxDef_7873 c t₀ b i j| ≤ 1 :=
  (hc.bound _ _ _).trans (by norm_num)

private lemma aux_eq_lem_4960 {c : T → T → ℝ} (hc : AuxStruct220 c) (t₀ b : T) (i j : G) :
    auxDef_7873 c t₀ b i j = -auxDef_7873 c t₀ b j i := by
  simp only [auxDef_7873, aux_sym_10413]
  rw [hc.anti b (i • t₀), hc.anti (i • t₀) (j • t₀), hc.anti (j • t₀) b]
  ring

private lemma aux_lem_11428 {c : T → T → ℝ} (hc : AuxStruct220 c) (t₀ b : T) :
    complexNormSumDef_4 (auxDef_7873 (G := G) c t₀ b) := by
  intro k x v aux_sym_6589
  have aux_sym_8919 : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, aux_sym_6589, Complex.zero_re]
  have aux_sym_6739 : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, aux_sym_6589, Complex.zero_im]
  have e1 : ∑ i, ∑ j, c b (x i • t₀) * (v i).re * (v j).im = 0 := by
    simp [← Finset.mul_sum, aux_sym_6739]
  have e2 : ∑ i, ∑ j, c (x j • t₀) b * (v i).re * (v j).im = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, aux_sym_8919]
  have key : ∑ i, ∑ j, auxDef_7873 c t₀ b (x i) (x j) * (v i).re * (v j).im =
      ∑ i, ∑ j, c (x i • t₀) (x j • t₀) * (v i).re * (v j).im := by
    simp only [auxDef_7873, aux_sym_10413, add_mul, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
  rw [key]
  exact hc.aux_sym_8827 k (fun i => x i • t₀) v aux_sym_6589

private lemma aux_lem_18032 {c : T → T → ℝ} (hc : AuxStruct220 c) (t₀ b b' : T) (i j : G) :
    auxDef_7873 c t₀ b i j + (c (j • t₀) b' - c (j • t₀) b) - (c (i • t₀) b' - c (i • t₀) b) =
      auxDef_7873 c t₀ b' i j := by
  simp only [auxDef_7873, aux_sym_10413]
  rw [hc.anti b (i • t₀), hc.anti b' (i • t₀)]
  ring

private lemma aux_eq_lem_5431 {c : T → T → ℝ} (aux_sym_2955 : ∀ (g : G) s t, c (g • s) (g • t) = c s t)
    (t₀ b : T) (g i j : G) : auxDef_7873 c t₀ b (g * i) (g * j) = auxDef_7873 c t₀ (g⁻¹ • b) i j := by
  have h1 := aux_sym_2955 g (g⁻¹ • b) (i • t₀)
  have h2 := aux_sym_2955 g (j • t₀) (g⁻¹ • b)
  rw [smul_inv_smul] at h1 h2
  simp only [auxDef_7873, aux_sym_10413, mul_smul, h1, h2, aux_sym_2955]

private lemma eq_of_complex_nhds_lem_4 {f f' : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] f') : aux_sym_2369 f t = aux_sym_2369 f' t := by
  simp only [aux_sym_2369, h.fderiv.fderiv_eq]

private lemma eq_of_complex_nhds_lem_5 {a a' : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : a =ᶠ[𝓝 t] a') :
    complexDerivDef_37 a t = complexDerivDef_37 a' t := by
  simp only [complexDerivDef_37, h.fderiv_eq]

section Data
variable {C : aux_sym_2191 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}

private lemma ne_zero_of_complex_lem_78 (hL : convexMvpolyPolyDef) (hD : aux_decl_860 G C π c s L) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : aux_decl_654 (C.pull π) O τ) :
    aux_decl_738 O (fun (g : G) t => s (g⁻¹ • τ t)) ∧ (∀ t ∈ O, ∃ g : G, s (g⁻¹ • τ t) ≠ 0) ∧
      ∀ t ∈ O, aux_sym_134 π s (π (τ t)) = complexNormSumDef_5 (fun (g : G) t => s (g⁻¹ • τ t)) t := by
  obtain ⟨-, -, -, -, h⟩ := hL X Z G C π hD.aux_sym_10485 hD.principal
  obtain ⟨-, -, -, aux_sym_9871⟩ := h O τ hτ
  obtain ⟨hF, hsum⟩ := aux_sym_9871 s L hD.aux_sym_1052 hD.cont
  refine ⟨hF, fun t ht => ?_, hsum⟩
  obtain ⟨h_step_54887, hp⟩ := hτ.2.2 t ht
  obtain ⟨z, hz, hs⟩ := hD.alive (aux_sym_283 t) (π (τ t)) ⟨h_step_54887, hp⟩
  obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z h_step_54887 hz
  exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩

omit [TopologicalSpace X] in
private lemma eq_of_complex_lem_582 {O : Set ℂ} {τ : ℂ → Z} (hτ : aux_decl_654 (C.pull π) O τ) {t : ℂ} (ht : t ∈ O) :
    C.p (π (τ t)) 0 = t :=
  congrFun (hτ.2.2 t ht).2 0

variable {t₀ : T} {u : Z → T → ℝ}

private lemma aux_eq_lem_8401 (hL : convexMvpolyPolyDef) (hC : complexDerivNormDef_14) (hD : aux_decl_860 G C π c s L)
    (hU : aux_decl_937 G C π c s t₀ u) (z : Z) (b b' : T) (m : ℝ) (hz : π z ∈ C.Ω)
    (hm : ∀ t, c t b' = c t b + m) : u z b' = u z b + m := by
  obtain ⟨-, -, -, hex, -⟩ := hL X Z G C π hD.aux_sym_10485 hD.principal
  obtain ⟨O, τ, hτ, hO, h_step_25136⟩ := hex z hz
  generalize C.p (π z) 0 = t at hO h_step_25136
  subst h_step_25136
  obtain ⟨hF, aux_sym_8036, h_step_25190⟩ := ne_zero_of_complex_lem_78 hL hD hτ
  have h1 := ((hC G O _ hF aux_sym_8036).2.1 t hO).tsum_eq
  have hp : ∀ g : G, ‖s (g⁻¹ • τ t)‖ ^ 2 / aux_sym_134 π s (π (τ t)) =
      aux_sym_10912 (fun (g : G) t => s (g⁻¹ • τ t)) t g := by
    intro g
    rw [h_step_25190 t hO]
    rfl
  have hsub := hU.sub (τ t) b b' hz
  simp only [hm, add_sub_cancel_left, hp, tsum_mul_left, h1, mul_one] at hsub
  linarith

private def complexDerivDef_30 (c : T → T → ℝ) (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) (τ : ℂ → Z) (b : T)
    (t : ℂ) : ℂ →L[ℝ] ℝ :=
  aux_sym_64 (auxDef_7873 (G := G) c t₀ b) (aux_sym_10912 fun (g : G) t => s (g⁻¹ • τ t)) t -
    fderiv ℝ (fun w => u (τ w) b) t

private lemma eq_of_complex_lem_286 (hL : convexMvpolyPolyDef) (hC : complexDerivNormDef_14) (hD : aux_decl_860 G C π c s L)
    (hU : aux_decl_937 G C π c s t₀ u) {O : Set ℂ} {τ : ℂ → Z} (hτ : aux_decl_654 (C.pull π) O τ) {t : ℂ}
    (ht : t ∈ O) (b b' : T) : complexDerivDef_30 (G := G) c s t₀ u τ b' t = complexDerivDef_30 (G := G) c s t₀ u τ b t := by
  obtain ⟨hF, aux_sym_8036, h_step_25190⟩ := ne_zero_of_complex_lem_78 hL hD hτ
  set κ : G → ℝ := fun g => c (g • t₀) b' - c (g • t₀) b
  have hκ : ∀ g, |κ g| ≤ 1 / 2 + |c b' b| := by
    intro g
    have h1 := hD.fld_912.bound (g • t₀) b' b
    have h2 : κ g = aux_sym_10413 c (g • t₀) b' b - c b' b := by
      simp only [κ, aux_sym_10413]
      rw [hD.fld_912.anti b (g • t₀)]
      ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨-, -, -, hconn⟩ := hC G O _ hF aux_sym_8036
  have hg := ((hconn _ (aux_le_lem_576 hD.fld_912 t₀ b)).2 t ht).2.1 κ _ hκ
  have h_step_26621 : (fun i j => auxDef_7873 c t₀ b i j + κ j - κ i) = auxDef_7873 c t₀ b' := by
    funext i j
    exact aux_lem_18032 hD.fld_912 t₀ b b' i j
  rw [h_step_26621] at hg
  have h_step_47938 : aux_sym_181 κ (aux_sym_10912 fun (g : G) t => s (g⁻¹ • τ t)) =ᶠ[𝓝 t] fun w => u (τ w) b' - u (τ w) b := by
    filter_upwards [hτ.1.mem_nhds ht] with w hw
    rw [hU.sub (τ w) b b' (hτ.2.2 w hw).1, h_step_25190 w hw]
    rfl
  have hdu : ∀ b, DifferentiableAt ℝ (fun w => u (τ w) b) t := fun b =>
    ((hU.smooth O τ b hτ).differentiableOn (by norm_num)).differentiableAt (hτ.1.mem_nhds ht)
  simp only [complexDerivDef_30]
  rw [hg, h_step_47938.fderiv_eq, fderiv_fun_sub (hdu b') (hdu b)]
  abel

private lemma eq_of_complex_eventually_lem_7 (hD : aux_decl_860 G C π c s L) (hU : aux_decl_937 G C π c s t₀ u) {O : Set ℂ}
    {τ τ' : ℂ → Z} (hτ : aux_decl_654 (C.pull π) O τ) {g : G} {t : ℂ} (ht : t ∈ O)
    (h : ∀ᶠ w in 𝓝 t, τ' w = g • τ w) (b : T) :
    complexDerivDef_30 (G := G) c s t₀ u τ' b t = complexDerivDef_30 (G := G) c s t₀ u τ (g⁻¹ • b) t := by
  have hf : ∀ w, τ' w = g • τ w → ∀ k : G, s (k⁻¹ • τ' w) = s ((g⁻¹ * k)⁻¹ • τ w) := by
    intro w hw k
    rw [hw, mul_inv_rev, inv_inv, mul_smul]
  have hp : ∀ w, τ' w = g • τ w → ∀ k : G, aux_sym_10912 (fun (k : G) t => s (k⁻¹ • τ' t)) w k =
      aux_sym_10912 (fun (k : G) t => s (k⁻¹ • τ t)) w (g⁻¹ * k) := by
    intro w hw k
    simp only [aux_sym_10912, complexNormSumDef_5, hf w hw]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖s (k⁻¹ • τ w)‖ ^ 2)
  have hconn : aux_sym_64 (auxDef_7873 c t₀ b) (aux_sym_10912 fun (k : G) t => s (k⁻¹ • τ' t)) t =
      aux_sym_64 (auxDef_7873 c t₀ (g⁻¹ • b)) (aux_sym_10912 fun (k : G) t => s (k⁻¹ • τ t)) t := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h] with w hw
    simp only [hp t h.self_of_nhds, hp w hw]
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [aux_eq_lem_5431 hD.aux_sym_5559]
  have hu : (fun w => u (τ' w) b) =ᶠ[𝓝 t] fun w => u (τ w) (g⁻¹ • b) := by
    filter_upwards [h, hτ.1.mem_nhds ht] with w hw h_step_18087
    have := hU.inv g (τ w) (g⁻¹ • b) (hτ.2.2 w h_step_18087).1
    rwa [smul_inv_smul, ← hw] at this
  simp only [complexDerivDef_30, hconn, hu.fderiv_eq]

end Data

theorem aux_lem_9138 : auxDef_12324 := by
  intro hL hC X Z G T _ _ _ _ _ C π c s L t₀ u hD hU
  classical
  let w : X → ℝ := fun x => Real.log (aux_sym_134 π s x)
  let aux_sym_5497 : X → (ℂ → Z) → Prop := fun x τ =>
    ∃ O, aux_decl_654 (C.pull π) O τ ∧ C.p x 0 ∈ O ∧ π (τ (C.p x 0)) = x
  let μ : X → ℝ := fun x =>
    if h : ∃ τ, aux_sym_5497 x τ then aux_sym_2369 (fun t => w (π (h.choose t))) (C.p x 0) else 0
  let a : X → ℂ →L[ℝ] ℝ := fun x =>
    if h : ∃ τ, aux_sym_5497 x τ then complexDerivDef_30 (G := G) c s t₀ u h.choose t₀ (C.p x 0) else 0
  have key : ∀ O τ, aux_decl_654 (C.pull π) O τ → ∀ t ∈ O,
      μ (π (τ t)) = aux_sym_2369 (fun t => w (π (τ t))) t ∧ a (π (τ t)) = complexDerivDef_30 (G := G) c s t₀ u τ t₀ t := by
    intro O τ hτ t ht
    have hx := eq_of_complex_lem_582 hτ ht
    have h : ∃ τ', aux_sym_5497 (π (τ t)) τ' := ⟨τ, O, hτ, by rw [hx]; exact ht, by rw [hx]⟩
    obtain ⟨O', hτ', ht', hπ⟩ := h.choose_spec
    rw [hx] at ht' hπ
    obtain ⟨-, -, -, -, h_step_6623⟩ := hL X Z G C π hD.aux_sym_10485 hD.principal
    obtain ⟨g, hg⟩ := ((h_step_6623 O' _ hτ').2.2.1 O τ t hτ ht' ht hπ.symm)
    refine ⟨?_, ?_⟩
    · simp only [μ, h, ↓reduceDIte, hx]
      refine eq_of_complex_nhds_lem_4 ?_
      filter_upwards [hg] with v aux_sym_6589
      rw [aux_sym_6589, hD.principal.inv]
    · simp only [a, h, ↓reduceDIte, hx]
      rw [eq_of_complex_eventually_lem_7 hD hU hτ' ht' hg, eq_of_complex_lem_286 hL hC hD hU hτ' ht' t₀ (g⁻¹ • t₀)]
  refine ⟨μ, a, hU.inv, fun z b b' m hz hm => aux_eq_lem_8401 hL hC hD hU z b b' m hz hm,
    fun O τ hτ => ?_⟩
  obtain ⟨hF, aux_sym_8036, h_step_25190⟩ := ne_zero_of_complex_lem_78 hL hD hτ
  obtain ⟨aux_sym_5417, -, -, hconn⟩ := hC G O _ hF aux_sym_8036
  set p := aux_sym_10912 fun (g : G) t => s (g⁻¹ • τ t)
  have hw : EqOn (fun t => w (π (τ t))) (fun t => Real.log (complexNormSumDef_5 (fun (g : G) t => s (g⁻¹ • τ t)) t)) O :=
    fun t ht => by simp only [w, h_step_25190 t ht]
  have hu : ∀ b, ContDiffOn ℝ 2 (fun t => u (τ t) b) O := fun b => hU.smooth O τ b hτ
  have hc0 := hconn _ (aux_le_lem_576 hD.fld_912 t₀ t₀)
  have aux_sym_4336 : ContDiffOn ℝ 1 (complexDerivDef_30 (G := G) c s t₀ u τ t₀) O :=
    hc0.1.sub ((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num))
  refine ⟨aux_sym_5417.congr hw, aux_sym_4336.congr fun t ht => (key O τ hτ t ht).2,
    fun b => (hu b).of_le (by norm_num), fun t ht => ⟨(key O τ hτ t ht).1, ?_, fun b => ?_⟩⟩
  · have h_step_51591 : aux_sym_2369 (fun t => w (π (τ t))) t = aux_sym_2369 (fun t => Real.log (complexNormSumDef_5 (fun (g : G) t => s (g⁻¹ • τ t)) t)) t :=
      eq_of_complex_nhds_lem_4 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))
    have ha : complexDerivDef_37 (fun t => a (π (τ t))) t = complexDerivDef_37 (complexDerivDef_30 (G := G) c s t₀ u τ t₀) t :=
      eq_of_complex_nhds_lem_5 (Filter.eventuallyEq_of_mem (hτ.1.mem_nhds ht) fun v aux_sym_6589 => (key O τ hτ v aux_sym_6589).2)
    have hA : DifferentiableAt ℝ (aux_sym_64 (auxDef_7873 (G := G) c t₀ t₀) p) t :=
      (hc0.1.differentiableOn one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hB : DifferentiableAt ℝ (fderiv ℝ fun w => u (τ w) t₀) t :=
      (((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hsymm := ((hu t₀).contDiffAt (hτ.1.mem_nhds ht)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have h_step_40068 : complexDerivDef_37 (complexDerivDef_30 (G := G) c s t₀ u τ t₀) t = complexDerivDef_37 (aux_sym_64 (auxDef_7873 (G := G) c t₀ t₀) p) t := by
      have : complexDerivDef_30 (G := G) c s t₀ u τ t₀ = fun v => aux_sym_64 (auxDef_7873 (G := G) c t₀ t₀) p v -
          fderiv ℝ (fun w => u (τ w) t₀) v := rfl
      rw [this, complexDerivDef_37, fderiv_fun_sub hA hB]
      simp only [sub_apply, complexDerivDef_37, hsymm 1 Complex.I]
      ring
    rw [(key O τ hτ t ht).1, ha, h_step_40068, h_step_51591]
    exact ((hc0.2 t ht).2.2 (aux_eq_lem_4960 hD.fld_912 t₀ t₀) (aux_lem_11428 hD.fld_912 t₀ t₀))
  · rw [(key O τ hτ t ht).1, (key O τ hτ t ht).2, ← eq_of_complex_lem_286 hL hC hD hU hτ ht t₀ b,
      eq_of_complex_nhds_lem_4 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))]
    have := ((hconn _ (aux_le_lem_576 hD.fld_912 t₀ b)).2 t ht).1
    simpa [complexDerivDef_30] using this

end aux_sym_5167.aux_sym_7962.Order
