import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology Complex

namespace aux_sym_5167.aux_sym_7962.Order

variable {ι : Type}

private lemma norm_sum_eq_lem_4 (x : lp (fun _ : ι => ℝ) 1) : ‖x‖ = ∑' i, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) x]
  simp [Real.norm_eq_abs]

private lemma aux_lem_23698 (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => |x i| := by
  have := (memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)).1 (lp.memℓp x)
  simpa [Real.norm_eq_abs] using this

private lemma aux_lem_10924 {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M)
    (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => κ i * x i := by
  refine Summable.of_norm_bounded ((aux_lem_23698 x).mul_left M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private lemma norm_sum_le_lem_3 {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    |∑' i, κ i * x i| ≤ M * ‖x‖ := by
  have hs := aux_lem_10924 hκ x
  rw [norm_sum_eq_lem_4, ← tsum_mul_left]
  calc |∑' i, κ i * x i| ≤ ∑' i, |κ i * x i| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i, M * |x i| := by
        refine Summable.tsum_le_tsum (fun i => ?_) hs.abs ((aux_lem_23698 x).mul_left M)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private def aux_sym_71 (κ : ι → ℝ) (M : ℝ) (hκ : ∀ i, |κ i| ≤ M) : lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, κ i * x i
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (aux_lem_10924 hκ x).tsum_add (aux_lem_10924 hκ y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
          tsum_mul_left] }
    M fun x => by simpa [Real.norm_eq_abs] using norm_sum_le_lem_3 hκ x

private lemma sum_eq_lem_845 {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    aux_sym_71 κ M hκ x = ∑' i, κ i * x i :=
  rfl

private lemma aux_lem_19982 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (a : ℝ)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : Summable fun j => o i j * a * y j :=
  aux_lem_10924 (M := K * |a|) (fun j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y

private lemma sum_lem_206 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : Summable fun i => ∑' j, o i j * x i * y j := by
  refine Summable.of_norm_bounded ((aux_lem_23698 x).mul_left (K * ‖y‖)) fun i => ?_
  rw [Real.norm_eq_abs]
  calc |∑' j, o i j * x i * y j| ≤ K * |x i| * ‖y‖ := norm_sum_le_lem_3 (κ := fun j => o i j * x i)
        (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y
    _ = K * ‖y‖ * |x i| := by ring

private lemma norm_sum_le_lem_29 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : |∑' j, o i j * y j| ≤ K * ‖y‖ :=
  norm_sum_le_lem_3 (ho i) y

private def linearMapNormSumDef (o : ι → ι → ℝ) (K : ℝ) (ho : ∀ i j, |o i j| ≤ K) :
    lp (fun _ : ι => ℝ) 1 →L[ℝ] lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ∑' i, (∑' j, o i j * y j) * x i)
      (fun x x' y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (aux_lem_10924 (norm_sum_le_lem_29 ho y) x).tsum_add
          (aux_lem_10924 (norm_sum_le_lem_29 ho y) x'))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left])
      (fun x y y' => by
        have hr : ∀ i, ∑' j, o i j * (y + y') j = ∑' j, o i j * y j + ∑' j, o i j * y' j := fun i => by
          simp only [lp.coeFn_add, Pi.add_apply, mul_add]
          exact (aux_lem_10924 (ho i) y).tsum_add (aux_lem_10924 (ho i) y')
        simp only [hr, add_mul]
        exact (aux_lem_10924 (norm_sum_le_lem_29 ho y) x).tsum_add
          (aux_lem_10924 (norm_sum_le_lem_29 ho y') x))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left,
          mul_assoc]))
    K fun x y => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      calc |∑' i, (∑' j, o i j * y j) * x i| ≤ K * ‖y‖ * ‖x‖ :=
            norm_sum_le_lem_3 (norm_sum_le_lem_29 ho y) x
        _ = K * ‖x‖ * ‖y‖ := by ring

private lemma sum_eq_lem_492 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : linearMapNormSumDef o K ho x y = ∑' i, ∑' j, o i j * x i * y j := by
  change ∑' i, (∑' j, o i j * y j) * x i = _
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun j => by ring

private lemma norm_le_lem_79 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (hK : 0 ≤ K) :
    ‖linearMapNormSumDef o K ho‖ ≤ K :=
  LinearMap.mkContinuous₂_norm_le _ hK _

private lemma aux_eq_lem_6602 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) (x y : lp (fun _ : ι => ℝ) 1) :
    linearMapNormSumDef o K ho y x = -linearMapNormSumDef o K ho x y := by
  have aux_sym_8200 : Summable fun q : ι × ι => o q.1 q.2 * x q.1 * y q.2 := by
    have h := summable_mul_of_summable_norm (f := fun i => |x i|) (g := fun j => |y j|)
      (by simpa using aux_lem_23698 x) (by simpa using aux_lem_23698 y)
    refine Summable.of_norm_bounded (h.mul_left K) fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ho q.1 q.2) (by positivity)
  rw [sum_eq_lem_492, sum_eq_lem_492, ← Summable.tsum_comm (f := fun b c => o b c * x b * y c) aux_sym_8200,
    ← tsum_neg]
  refine tsum_congr fun i => ?_
  rw [← tsum_neg]
  exact tsum_congr fun j => by rw [hanti]; ring

private lemma aux_lem_31284 {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) (ho' : ∀ i j, |o i j + κ j - κ i| ≤ K + 2 * M)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) (x y : lp (fun _ : ι => ℝ) 1) :
    linearMapNormSumDef (fun i j => o i j + κ j - κ i) (K + 2 * M) ho' x y =
      linearMapNormSumDef o K ho x y + aux_sym_71 1 1 h1 x * aux_sym_71 κ M hκ y - aux_sym_71 κ M hκ x * aux_sym_71 1 1 h1 y := by
  have hx : Summable fun i => x i := (aux_lem_23698 x).of_abs
  have hy : Summable fun j => y j := (aux_lem_23698 y).of_abs
  simp only [sum_eq_lem_492, sum_eq_lem_845, Pi.one_apply, one_mul]
  have aux_sym_10077 : ∀ i, ∑' j, (o i j + κ j - κ i) * x i * y j =
      ∑' j, o i j * x i * y j + x i * ∑' j, κ j * y j - κ i * x i * ∑' j, y j := fun i => by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (aux_lem_19982 ho (x i) y i).tsum_add ((aux_lem_10924 hκ y).mul_left (x i)),
      ← ((aux_lem_19982 ho (x i) y i).add ((aux_lem_10924 hκ y).mul_left (x i))).tsum_sub
        (hy.mul_left (κ i * x i))]
    exact tsum_congr fun j => by ring
  rw [tsum_congr aux_sym_10077,
    ((sum_lem_206 ho x y).add (hx.mul_right _)).tsum_sub
      ((aux_lem_10924 hκ x).mul_right _),
    (sum_lem_206 ho x y).tsum_add (hx.mul_right _), tsum_mul_right, tsum_mul_right]

section Map

variable {O : Set ℂ} {P : ℂ → lp (fun _ : ι => ℝ) 1} {p : ℂ → ι → ℝ}

private lemma eq_of_complex_lem_669 (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) {s : ℂ} (hs : s ∈ O) : aux_sym_181 κ p s = aux_sym_71 κ M hκ (P s) := by
  simp only [aux_sym_181, sum_eq_lem_845, hPp s hs]

private lemma deriv_eq_of_complex_lem_24 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O) (hPp : ∀ s ∈ O, ∀ i, P s i = p s i)
    {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {t : ℂ} (ht : t ∈ O) :
    aux_sym_64 o p t = (linearMapNormSumDef o K ho (P t)).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have aux_sym_398 : (fun w => ∑' i, ∑' j, o i j * p t i * p w j) =ᶠ[𝓝 t]
      fun w => linearMapNormSumDef o K ho (P t) (P w) := by
    filter_upwards [hO.mem_nhds ht] with w hw
    simp only [sum_eq_lem_492, hPp t ht, hPp w hw]
  unfold aux_sym_64
  rw [aux_sym_398.fderiv_eq]
  exact ((linearMapNormSumDef o K ho (P t)).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma deriv_eq_of_complex_lem_16 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) {t : ℂ}
    (ht : t ∈ O) : fderiv ℝ (aux_sym_181 κ p) t = (aux_sym_71 κ M hκ).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have aux_sym_398 : aux_sym_181 κ p =ᶠ[𝓝 t] fun s => aux_sym_71 κ M hκ (P s) := by
    filter_upwards [hO.mem_nhds ht] with s hs using eq_of_complex_lem_669 hPp hκ hs
  rw [aux_sym_398.fderiv_eq]
  exact ((aux_sym_71 κ M hκ).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma deriv_eq_zero_of_complex_lem_5 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) {t : ℂ} (ht : t ∈ O) (u : ℂ) :
    aux_sym_71 1 1 h1 (fderiv ℝ P t u) = 0 := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have aux_sym_398 : (fun s => aux_sym_71 1 1 h1 (P s)) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [hO.mem_nhds ht] with s hs
    rw [sum_eq_lem_845]
    simpa [hPp s hs] using (hsum s hs).tsum_eq
  have h : fderiv ℝ (fun s => aux_sym_71 1 1 h1 (P s)) t = (aux_sym_71 1 1 h1).comp (fderiv ℝ P t) :=
    ((aux_sym_71 1 1 h1).hasFDerivAt.comp t hd.hasFDerivAt).fderiv
  rw [aux_sym_398.fderiv_eq, fderiv_const_apply] at h
  simpa using (congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h).symm

private lemma aux_lem_28394 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) :
    ContDiffOn ℝ 1 (aux_sym_64 o p) O := by
  exact (ContDiffOn.clm_comp ((linearMapNormSumDef o K ho).contDiff.comp_contDiffOn (hP.of_le (by norm_num)))
    (hP.fderiv_of_isOpen hO (by norm_num))).congr fun s hs => deriv_eq_of_complex_lem_24 hO hP hPp ho hs

private lemma deriv_eq_of_complex_lem_6 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) {t : ℂ} (ht : t ∈ O) :
    complexDerivDef_37 (aux_sym_64 o p) t = 2 * linearMapNormSumDef o K ho (fderiv ℝ P t 1) (fderiv ℝ P t I) := by
  have h_step_26073 : ContDiffAt ℝ 2 P t := hP.contDiffAt (hO.mem_nhds ht)
  have hD : HasFDerivAt P (fderiv ℝ P t) t := (h_step_26073.differentiableAt (by norm_num)).hasFDerivAt
  have h_step_3639 : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) t) t :=
    ((h_step_26073.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hB : HasFDerivAt (fun s => linearMapNormSumDef o K ho (P s)) ((linearMapNormSumDef o K ho).comp (fderiv ℝ P t)) t :=
    (linearMapNormSumDef o K ho).hasFDerivAt.comp t hD
  have heq : aux_sym_64 o p =ᶠ[𝓝 t] fun s => (linearMapNormSumDef o K ho (P s)).comp (fderiv ℝ P s) :=
    Filter.eventually_of_mem (hO.mem_nhds ht) fun s hs => deriv_eq_of_complex_lem_24 hO hP hPp ho hs
  have hsymm : fderiv ℝ (fderiv ℝ P) t 1 I = fderiv ℝ (fderiv ℝ P) t I 1 :=
    h_step_26073.isSymmSndFDerivAt (by simp) 1 I
  unfold complexDerivDef_37
  rw [heq.fderiv_eq, (hB.clm_comp h_step_3639).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hsymm, aux_eq_lem_6602 ho hanti (fderiv ℝ P t 1) (fderiv ℝ P t I)]
  ring

private lemma complex_norm_le_lem_23 (v : ℂ) (x y : ℝ) :
    |v.re * x + v.im * y| ≤ ‖(⟨x, y⟩ : ℂ)‖ * ‖v‖ := by
  have h : v.re * x + v.im * y = (starRingEnd ℂ v * ⟨x, y⟩).re := by simp [Complex.mul_re]
  rw [h]
  calc _ ≤ ‖starRingEnd ℂ v * ⟨x, y⟩‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_conj, mul_comm]

private lemma norm_le_of_complex_deriv_lem_12 (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (hnn : ∀ s ∈ O, ∀ i, 0 ≤ p s i) {o : ι → ι → ℝ} (ho : ∀ i j, |o i j| ≤ 1) {t : ℂ} (ht : t ∈ O)
    {c : ℝ} (hc : ∀ A : Finset ι, ∑ i ∈ A, ‖(⟨fderiv ℝ P t 1 i, fderiv ℝ P t I i⟩ : ℂ)‖ ≤ c) :
    ‖aux_sym_64 o p t‖ ≤ c := by
  rw [deriv_eq_of_complex_lem_24 hO hP hPp ho ht]
  have hc0 : 0 ≤ c := by simpa using hc ∅
  have hXs : Summable fun j => ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ :=
    summable_of_sum_le (fun j => norm_nonneg _) hc
  have h_step_18364 : ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ ≤ c := hXs.tsum_le_of_sum_le hc
  have h_step_43576 : ‖P t‖ = 1 := by
    rw [norm_sum_eq_lem_4]
    simp_rw [hPp t ht, abs_of_nonneg (hnn t ht _)]
    exact (hsum t ht).tsum_eq
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  have aux_sym_6589 : fderiv ℝ P t v = v.re • fderiv ℝ P t 1 + v.im • fderiv ℝ P t I := by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [show (v.re : ℂ) + v.im * I = v.re • (1 : ℂ) + v.im • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul]
  have h_step_38058 : ‖fderiv ℝ P t v‖ ≤ c * ‖v‖ := by
    rw [norm_sum_eq_lem_4]
    calc ∑' j, |fderiv ℝ P t v j|
        ≤ ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ * ‖v‖ := by
          refine (aux_lem_23698 _).tsum_le_tsum (fun j => ?_) (hXs.mul_right _)
          rw [aux_sym_6589]
          simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            complex_norm_le_lem_23 v (fderiv ℝ P t 1 j) (fderiv ℝ P t I j)
      _ = (∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖) * ‖v‖ := tsum_mul_right
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right h_step_18364 (norm_nonneg _)
  calc ‖linearMapNormSumDef o 1 ho (P t) (fderiv ℝ P t v)‖ ≤ ‖linearMapNormSumDef o 1 ho (P t)‖ * ‖fderiv ℝ P t v‖ :=
        (linearMapNormSumDef o 1 ho (P t)).le_opNorm _
    _ ≤ (‖linearMapNormSumDef o 1 ho‖ * ‖P t‖) * ‖fderiv ℝ P t v‖ :=
        mul_le_mul_of_nonneg_right ((linearMapNormSumDef o 1 ho).le_opNorm _) (norm_nonneg _)
    _ ≤ (1 * 1) * (c * ‖v‖) := by
        gcongr
        · exact norm_le_lem_79 ho zero_le_one
        · exact h_step_43576.le
    _ = c * ‖v‖ := by ring

end Map

theorem aux_lem_4282 : auxDef_1688 := by
  intro hF hIP ι O f hf hz
  obtain ⟨aux_sym_5417, P, hP, h_step_26073⟩ := hF ι O f hf hz
  have hO : IsOpen O := hf.1
  have hPp : ∀ s ∈ O, ∀ i, P s i = aux_sym_10912 f s i := fun s hs => (h_step_26073 s hs).1
  have hsum : ∀ s ∈ O, HasSum (aux_sym_10912 f s) 1 := fun s hs => (h_step_26073 s hs).2.1
  have hnn : ∀ s ∈ O, ∀ i, 0 ≤ aux_sym_10912 f s i := fun s _ i =>
    div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1 := fun i => by simp
  refine ⟨aux_sym_5417, hsum, fun κ M hκ => ?_, fun o ho =>
    ⟨aux_lem_28394 hO hP hPp ho, fun t ht => ⟨?_, fun κ M hκ => ?_, fun hanti hiso => ?_⟩⟩⟩
  · exact ((aux_sym_71 κ M hκ).contDiff.comp_contDiffOn hP).congr fun s hs => eq_of_complex_lem_669 hPp hκ hs
  · have h_step_51591 := (h_step_26073 t ht).2.2
    have hl : 0 ≤ aux_sym_2369 (fun t => Real.log (complexNormSumDef_5 f t)) t := by simpa using h_step_51591 ∅
    have hc := norm_le_of_complex_deriv_lem_12 hO hP hPp hsum hnn ho ht fun A => Real.le_sqrt_of_sq_le (h_step_51591 A)
    calc ‖aux_sym_64 o (aux_sym_10912 f) t‖ ^ 2 ≤ √(aux_sym_2369 (fun t => Real.log (complexNormSumDef_5 f t)) t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = _ := Real.sq_sqrt hl
  · have ho' : ∀ i j, |o i j + κ j - κ i| ≤ 1 + 2 * M := fun i j => by
      have := abs_sub (o i j + κ j) (κ i)
      have := abs_add_le (o i j) (κ j)
      linarith [ho i j, hκ i, hκ j]
    rw [deriv_eq_of_complex_lem_24 hO hP hPp ho' ht, deriv_eq_of_complex_lem_24 hO hP hPp ho ht, deriv_eq_of_complex_lem_16 hO hP hPp hκ ht]
    ext u
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply]
    have hP1 : aux_sym_71 1 1 h1 (P t) = 1 := by
      rw [sum_eq_lem_845]
      simpa [hPp t ht] using (hsum t ht).tsum_eq
    rw [aux_lem_31284 ho hκ ho' h1, deriv_eq_zero_of_complex_lem_5 hO hP hPp hsum h1 ht u, hP1]
    ring
  · rw [deriv_eq_of_complex_lem_6 hO hP hPp ho hanti ht, sum_eq_lem_492]
    have aux_sym_6647 : ∀ u : ℂ, HasSum (fun j => fderiv ℝ P t u j) 0 := fun u => by
      have h := deriv_eq_zero_of_complex_lem_5 hO hP hPp hsum h1 ht u
      rw [sum_eq_lem_845] at h
      simp only [Pi.one_apply, one_mul] at h
      simpa [h] using (aux_lem_23698 (fderiv ℝ P t u)).of_abs.hasSum
    have aux_sym_6589 : HasSum (fun j => (⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)) 0 :=
      (Complex.hasSum_iff _ _).2 ⟨aux_sym_6647 1, aux_sym_6647 I⟩
    have key := hIP ι o _ 1 _ ho hiso (h_step_26073 t ht).2.2 aux_sym_6589
    rw [abs_mul, abs_two]
    linarith

end aux_sym_5167.aux_sym_7962.Order
