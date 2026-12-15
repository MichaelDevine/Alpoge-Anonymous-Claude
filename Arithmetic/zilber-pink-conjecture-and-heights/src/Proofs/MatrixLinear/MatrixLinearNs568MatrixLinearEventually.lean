import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs218MatrixLinear836

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearNs568

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.MatrixLinearNs218

theorem matrix_linear_eventually_lem_152 : ∀ᶠ m in PolynomialRingsNs2228, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem matrix_linear_exists_lem_982 {α : Type} {T : ℕ → ℝ} (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) {S : CoreArithmeticStruct102 α} (hB : ContainsSpecialLinear T S)
    {P : ℕ → α → Prop} (hP : ArtinGaloisNs2186 S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, matrix_linear_eq_zero_lem_508 x hx⟩

theorem mvpoly_poly_tot_deg_le_lem_84 {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem mvpoly_poly_tot_deg_le_lem_150 {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem core_arithmetic_eq_lem_23350 : TensorLiouvilleNs66.MatrixLinearNs218.IsTotDegLePred2 := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [mvpolyPolyDef_1148, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mvpoly_poly_tot_deg_le_lem_84 _ _) (mvpoly_poly_tot_deg_le_lem_150 _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mvpoly_poly_tot_deg_le_lem_84 _ _) (mvpoly_poly_tot_deg_le_lem_150 _))
  · simp only [mvpolyPolyDef_1148, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (mvpoly_poly_tot_deg_le_lem_150 _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem core_arithmetic_eq_lem_20900 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyEqZeroPred38 := by
  intro n k c c' pr PolynomialRingsNs1066 a d ζ h l
  obtain ⟨-, -, h_step_hyp_18170, matrixLinearDef_1242⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := h_step_hyp_18170 e
    simp only [mvpolyPolyDef_420] at hm
    simp only [mvpolyPolyDef_1148, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [mvpolyPolyDef_1148, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination matrixLinearDef_1242 l

theorem core_arithmetic_eq_lem_13258 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyEqZeroPred4 := by
  intro n k c c' pr PolynomialRingsNs1066 T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩
  · have h1 := hr (Sum.inl e)
    simp only [mvpolyPolyDef_1148, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [mvpolyPolyDef_420]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [mvpolyPolyDef_1148, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem matrix_linear_prop_of_mvpoly_poly_lem_346 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : MatrixLinearStruct310 c c' → ℤ} {ζ : CoreArithmeticNs2294 n k → ℂ} (h : IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T a d ζ) : IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def matrixLinearDef_1036 {n k : ℕ} (z : CoreArithmeticNs2294 n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem matrix_linear_eq_lem_11978 {n k : ℕ} (z : CoreArithmeticNs2294 n k → ℂ) : mvpolyPolyDef_626 (matrixLinearDef_1036 z) = z := by
  funext v
  simp [mvpolyPolyDef_626, matrixLinearDef_1036]

theorem matrix_linear_eq_lem_1214 {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : mvpolyPolyDef_626 x = mvpolyPolyDef_626 y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [mvpolyPolyDef_626] using h1

theorem matrix_linear_prop_of_mvpoly_poly_lem_62 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : IsMvpolyPolyEventuallyPred4 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a) m p) : IsMvpolyPolyPropPred58 pr PolynomialRingsNs1066 (a m) (mvpolyPolyDef_626 p) := by
  obtain ⟨d, ζ, hd, hζ, h0, coeff_ne_zero_of_val_lem, hR, hH⟩ := h
  refine ⟨d, fun s => mvpolyPolyDef_626 (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show mvpolyPolyDef_626 (ζ 0) = mvpolyPolyDef_626 p
    rw [h0]
  · intro matrix_linear_eq_of_mvpoly_poly_lem_12
    apply coeff_ne_zero_of_val_lem
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
    exact matrix_linear_eq_lem_1214 hs

theorem core_arithmetic_eq_lem_6740 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyEqPred28 := by
  intro H n k c c' pr PolynomialRingsNs1066 ε hε
  classical
  by_contra coeff_ne_zero_of_val_lem
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (MatrixLinearNs1282 : Finset (CoreArithmeticNs2294 n k → ℂ)),
      (∀ ζ ∈ MatrixLinearNs1282, ∃ d : MatrixLinearStruct310 c c' → ℤ, IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T a d ζ) ∧ c0 * T ^ ε < (MatrixLinearNs1282.card : ℝ) ∧
      ∀ p ∈ MatrixLinearNs1282, ¬ IsMvpolyPolyPropPred58 pr PolynomialRingsNs1066 a p := by
    intro c0
    by_contra h'
    apply coeff_ne_zero_of_val_lem
    refine ⟨c0, fun T hT a MatrixLinearNs1282 h_mem_hyp_4102 hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, MatrixLinearNs1282, h_mem_hyp_4102, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T val_fld_5822 a MatrixLinearNs1282 h_mem_hyp_4102 hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using h_mem_hyp_4102
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : ArtinGaloisNs56 (n + k) 0 := fun m => (MatrixLinearNs1282 m).image (fun z => (matrixLinearDef_1036 z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → MatrixLinearStruct310 c c' → ℤ :=
    fun m x => if h : mvpolyPolyDef_626 x.1 ∈ MatrixLinearNs1282 m then G m (mvpolyPolyDef_626 x.1) h else 0
  refine H n k c c' pr PolynomialRingsNs1066 T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (val_fld_5822 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) PolynomialRingsNs2228 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : mvpolyPolyDef_626 x.1 ∈ MatrixLinearNs1282 m := by
      rw [← hzx, matrix_linear_eq_lem_11978]
      exact hz
    have hg : g m x = G m (mvpolyPolyDef_626 x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 (T' m) (a m) (g m x) (mvpolyPolyDef_626 x.1)
      rw [hg]
      exact matrix_linear_prop_of_mvpoly_poly_lem_346 (le_max_left _ _) (hG m _ hx1)
    · intro h_step_hyp_40584
      exact hA m _ hx1 (matrix_linear_prop_of_mvpoly_poly_lem_62 h_step_hyp_40584)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [matrix_linear_eventually_lem_152] with m hm
    have hcard : (S m).card = (MatrixLinearNs1282 m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => mvpolyPolyDef_626 x.1) hzw
      simpa [matrix_linear_eq_lem_11978] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_step_hyp_45116 : 1 ≤ T m ^ ε := Real.one_le_rpow (val_fld_5822 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_step_hyp_45116
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (val_fld_5822 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem log_le_lem_1204 (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have val_fld_128 : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def IsMatrixLinearLePred118 {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if MatrixLinearNs1324 T m < (x.1 j).im then 0 else if (x.1 j).im < -MatrixLinearNs1324 T m then 1 else 2

theorem matrix_linear_le_lem_524 (T : ℕ → ℝ) (m : ℕ) : 0 ≤ MatrixLinearNs1324 T m := by
  unfold MatrixLinearNs1324
  positivity

theorem core_arithmetic_eq_lem_12278 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyExistsPred304 := by
  intro hP n k c c' pr PolynomialRingsNs1066 T a S g hT h_step_hyp_52782 val_fld_6034 hMax
  classical
  let F : (Fin (n + k) → Fin 3) → ArtinGaloisNs56 (n + k) 0 :=
    fun P m => (S m).filter (fun x => IsMatrixLinearLePred118 T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F val_fld_6034
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, IsMatrixLinearLePred118 T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, h_step_hyp_37832⟩ := matrix_linear_exists_lem_982 hT hb (core_arithmetic_prop_lem_3008 h_step_hyp_52782 hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := h_step_hyp_37832.1.2.2.2.2 i
      simpa [mvpolyPolyDef_626] using h1
    have hp1 : IsMatrixLinearLePred118 T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold IsMatrixLinearLePred118 at hp1
    have hL := matrix_linear_le_lem_524 T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have h_mem_hyp_3830 : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ TensorLiouvilleNs66.GL.IsSubmoduleAbsSumEventuallyPred T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : IsMatrixLinearLePred118 T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold IsMatrixLinearLePred118 at hy2
      have hb2 : |(y.1 j).im| ≤ MatrixLinearNs1324 T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (log_le_lem_1204 η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : IsMatrixLinearLePred118 T m x j = P j := congrFun (hpat m x hx) j
    unfold IsMatrixLinearLePred118 at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show MatrixLinearNs1324 T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show MatrixLinearNs1324 T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (h_mem_hyp_3830 hpj.symm).elim

section ArtinGaloisNs1262

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ}

theorem tendsto_eq_lem_192 {f g : ℕ → X N ℓ → ℂ} (h : IsCoreArithmeticExistsPred364 T S f) (e : f = g) : IsCoreArithmeticExistsPred364 T S g := e ▸ h

theorem tendsto_eq_lem_32 (h_step_hyp_19634 : IsTendstoEqPred16) (hT : Tendsto T PolynomialRingsNs2228 atTop) : IsCoreArithmeticExistsPred364 T S (fun _ _ => (1 : ℂ)) :=
  (h_step_hyp_19634 N ℓ T hT S).1

theorem matrix_linear_eq_of_tendsto_lem (h_step_hyp_19634 : IsTendstoEqPred16) (hT : Tendsto T PolynomialRingsNs2228 atTop) (i : Fin N) :
    IsCoreArithmeticExistsPred364 T S (fun _ x => x.1 i) :=
  (h_step_hyp_19634 N ℓ T hT S).2 i

theorem matrix_linear_eq_of_tendsto_lem_2 (h_step_hyp_59336 : IsTendstoEqPred12) (hT : Tendsto T PolynomialRingsNs2228 atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : IsCoreArithmeticExistsPred364 T S f) : IsCoreArithmeticExistsPred364 T S (fun m x => a m * f m x) := h_step_hyp_59336 N ℓ T hT S a f hf

theorem matrix_linear_eq_of_tendsto_lem_4 (h_step_hyp_59336 : IsTendstoEqPred12) (h_step_hyp_19634 : IsTendstoEqPred16) (hT : Tendsto T PolynomialRingsNs2228 atTop) (a : ℕ → ℂ) :
    IsCoreArithmeticExistsPred364 T S (fun m _ => a m) :=
  tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT a (tendsto_eq_lem_32 h_step_hyp_19634 hT)) (by funext m x; simp)

theorem matrix_linear_eq_of_tendsto_lem_14 (h_step_hyp_62540 : IsTendstoEqPred14) (hT : Tendsto T PolynomialRingsNs2228 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : IsCoreArithmeticExistsPred364 T S f)
    (hg : IsCoreArithmeticExistsPred364 T S g) : IsCoreArithmeticExistsPred364 T S (fun m x => f m x + g m x) := h_step_hyp_62540 N ℓ T hT S f g hf hg

theorem matrix_linear_eq_of_tendsto_lem_10 (h1b : IsTendstoEqPred10) (hT : Tendsto T PolynomialRingsNs2228 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : IsCoreArithmeticExistsPred364 T S f)
    (hg : IsCoreArithmeticExistsPred364 T S g) : IsCoreArithmeticExistsPred364 T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem matrix_linear_eq_of_tendsto_lem_6 (h_step_hyp_62540 : IsTendstoEqPred14) (h_step_hyp_59336 : IsTendstoEqPred12) (hT : Tendsto T PolynomialRingsNs2228 atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : IsCoreArithmeticExistsPred364 T S f) (hg : IsCoreArithmeticExistsPred364 T S g) : IsCoreArithmeticExistsPred364 T S (fun m x => f m x - g m x) :=
  tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT hf (matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT (fun _ => -1) hg)) (by funext m x; ring)

theorem sum_mem_of_tendsto_lem_2 (h_step_hyp_62540 : IsTendstoEqPred14) (h_step_hyp_59336 : IsTendstoEqPred12) (h_step_hyp_19634 : IsTendstoEqPred16) (hT : Tendsto T PolynomialRingsNs2228 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, IsCoreArithmeticExistsPred364 T S (f i)) :
    IsCoreArithmeticExistsPred364 T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_4 h_step_hyp_59336 h_step_hyp_19634 hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem prod_mem_of_tendsto_lem (h1b : IsTendstoEqPred10) (h_step_hyp_19634 : IsTendstoEqPred16) (hT : Tendsto T PolynomialRingsNs2228 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, IsCoreArithmeticExistsPred364 T S (f i)) :
    IsCoreArithmeticExistsPred364 T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact tendsto_eq_lem_192 (tendsto_eq_lem_32 h_step_hyp_19634 hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_10 h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem matrix_linear_eq_of_tendsto_lem_8 (h1b : IsTendstoEqPred10) (h_step_hyp_19634 : IsTendstoEqPred16) (hT : Tendsto T PolynomialRingsNs2228 atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : IsCoreArithmeticExistsPred364 T S f) (k : ℕ) : IsCoreArithmeticExistsPred364 T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact tendsto_eq_lem_192 (tendsto_eq_lem_32 h_step_hyp_19634 hT) (by funext m x; simp)
  | succ k ih => exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_10 h1b hT ih hf) (by funext m x; ring)

theorem mvpoly_poly_eq_lem_1338 (h_step_hyp_62540 : IsTendstoEqPred14) (h1b : IsTendstoEqPred10) (h_step_hyp_59336 : IsTendstoEqPred12) (h_step_hyp_19634 : IsTendstoEqPred16)
    (hT : Tendsto T PolynomialRingsNs2228 atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, IsCoreArithmeticExistsPred364 T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    IsCoreArithmeticExistsPred364 T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine sum_mem_of_tendsto_lem_2 h_step_hyp_62540 h_step_hyp_59336 h_step_hyp_19634 hT A _ fun d _ => ?_
  exact matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT (fun m => (Q m).coeff d)
    (prod_mem_of_tendsto_lem h1b h_step_hyp_19634 hT Finset.univ _ fun k _ => matrix_linear_eq_of_tendsto_lem_8 h1b h_step_hyp_19634 hT (ha k) (d k))

theorem matrix_linear_eq_lem_13898 (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : IsCoreArithmeticExistsPred364 T S (fun m x => A m * complexAnalyticDef_42 (L x.1)) := by
  let π : ConvexMeasureNs1122 ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    coprime_ne_zero_lem_8 := fun _ j => Fin.elim0 j
    tendsto_eventually_lem_16 := tendsto_const_nhds }
  refine ⟨π, fun w => complexAnalyticDef_42 (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.nu_2 m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.nu_2 m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => complexAnalyticDef_42 (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end ArtinGaloisNs1262

def matrixLinearDef_678 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def discrAnalyticDef : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem diff_on_diff_analytic_eq_lem : AnalyticOnNhd ℂ matrixLinearDef_678 (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem discr_diff_on_diff_eq_lem : AnalyticOnNhd ℂ discrAnalyticDef (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem matrix_linear_eq_lem_14028 (w : ℂ) : Function.Periodic.qParam 1 w = complexAnalyticDef_42 w := by
  simp [Function.Periodic.qParam, complexAnalyticDef_42]

theorem discr_eq_lem_14 (τ : UpperHalfPlane) : matrixLinearDef_678 (complexAnalyticDef_42 τ) = ModularForm.E₄ τ := by
  rw [← matrix_linear_eq_lem_14028]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem discr_exp_norm_eq_lem_2 (τ : UpperHalfPlane) : discrAnalyticDef (complexAnalyticDef_42 τ) = ModularForm.discriminant τ := by
  rw [← matrix_linear_eq_lem_14028]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem exp_norm_le_lem_30 (w : ℂ) : ‖complexAnalyticDef_42 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [complexAnalyticDef_42, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_le_lem_854 (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖complexAnalyticDef_42 w‖ ≤ 1 / 2 := by
  rw [exp_norm_le_lem_30]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem matrix_linear_ne_zero_lem_542 (a b : ℂ) : complexAnalyticDef_42 (a + b) = complexAnalyticDef_42 a * complexAnalyticDef_42 b := by
  unfold complexAnalyticDef_42
  rw [mul_add, Complex.exp_add]

theorem sum_ne_zero_lem_58 (w : ℂ) : complexAnalyticDef_42 w ≠ 0 := Complex.exp_ne_zero _

section h_step_hyp_53924

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem sum_eq_lem_2592
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (h_exists_hyp_268 j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem sum_eq_lem_672
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [sum_eq_lem_2592 μ μ' κ κ' h_exists_hyp_268 j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem sum_eq_lem_1840
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [sum_eq_lem_2592 μ μ' κ κ' h_exists_hyp_268]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem sum_eq_zero_of_lin_indep_submodule_lem (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℚ (Set.range μ) = Λ)
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have core_arithmetic_eq_lem_15176 := sum_eq_lem_1840 μ μ' κ κ' h_exists_hyp_268 (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := core_arithmetic_eq_lem_15176
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← mvpoly_poly_submodule_exists_lem_6]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have h_sum_hyp_130 : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, h_sum_hyp_130⟩
  have h_ne_zero_hyp_1368 : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [h_sum_hyp_130]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := core_arithmetic_eq_lem_15176
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A h_ne_zero_hyp_1368 k

end h_step_hyp_53924

theorem tot_deg_le_of_mvpoly_poly_lem_162 {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem sum_eq_lem_250 {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_abs_sum_le_lem_10 (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem norm_abs_sum_le_lem_20 {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, norm_abs_sum_le_lem_10]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem abs_sum_le_lem_224 {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev AbsSumStruct2 (c c' s' ℓ : ℕ) : Type := MatrixLinearStruct310 c c' ⊕ Fin s' ⊕ Fin ℓ

def MvpolyPolyStruct54 {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → MatrixLinearStruct310 c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    AbsSumStruct2 c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev MvpolyPolyStruct290 {n k : ℕ} (c c' : ℕ) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)) : Type :=
  MatrixLinearStruct310 c c' ⊕ {F // F ∈ PolynomialRingsNs1066} ⊕ Fin c ⊕ Fin c'

structure MatrixLinearNs1998 (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → MatrixLinearStruct310 c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : MatrixLinearStruct310 c c' → ℕ → MvPolynomial (MatrixLinearStruct310 c c') ℂ

namespace MatrixLinearNs1998

variable {n k c c' : ℕ} (cd : MatrixLinearNs1998 n k c c')

def PolynomialRingsNs1072 : ℕ := Fintype.card (AbsSumStruct2 c c' cd.s' cd.ℓ)

def matrixLinearDef_1608 : AbsSumStruct2 c c' cd.s' cd.ℓ ≃ Fin cd.PolynomialRingsNs1072 := Fintype.equivFin _

def absDef_232 : AbsSumStruct2 c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := MvpolyPolyStruct54 cd.T cd.g cd.μ cd.μ'

def prod_eq_of_matrix_sum_lem (y : X cd.PolynomialRingsNs1072 cd.ℓ) (p : AbsSumStruct2 c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.matrixLinearDef_1608 p)

def matrixLinearDef_1392 (m : ℕ) (x : X (n + k) 0) (p : AbsSumStruct2 c c' cd.s' cd.ℓ) : ℂ :=
  cd.absDef_232 p m x - cd.absDef_232 p m (cd.x0 m)

def sumDef_212 (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def IsCoreArithmeticEqPred10 (m : ℕ) (x : X (n + k) 0) : X cd.PolynomialRingsNs1072 cd.ℓ :=
  (fun q => cd.matrixLinearDef_1392 m x (cd.matrixLinearDef_1608.symm q), cd.sumDef_212 x)

def matrixLinearDef_936 (m : ℕ) (e : MatrixLinearStruct310 c c') : ℤ := cd.g m (cd.x0 m) e

def matrixLinearDef_490 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (e : MatrixLinearStruct310 c c') : ℂ :=
  ((cd.matrixLinearDef_936 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.prod_eq_of_matrix_sum_lem y (Sum.inl e)

def matrixLinearDef_10 (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def submoduleDef_8 (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.matrixLinearDef_10 m j

def PolynomialRingsNs1206 (m : ℕ) : Fin cd.ℓ → ℂ := cd.sumDef_212 (cd.x0 m)

def sumDef_334 (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.submoduleDef_8 m i

def matrixLinearDef_1218 (j : Fin (n + k)) : (Fin cd.PolynomialRingsNs1072 → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.matrixLinearDef_1608 (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def matrixLinearDef_1552 (j : Fin (n + k)) : X cd.PolynomialRingsNs1072 cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.matrixLinearDef_1218 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.sumDef_334 m j + cd.matrixLinearDef_1552 j y

def submoduleZmodSubmoduleDef : X cd.PolynomialRingsNs1072 cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.matrixLinearDef_1552 j

def sumDef_46 (m : ℕ) (t : Fin cd.PolynomialRingsNs1072 → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.sumDef_334 m j + cd.matrixLinearDef_1218 j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.PolynomialRingsNs1206 m i + ((cd.T m : ℝ) : ℂ) * t (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr i))))

def matrixLinearDef_1242 (m : ℕ) : X cd.PolynomialRingsNs1072 cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def matrixLinearDef_906 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (i : Fin n) : ℂ := complexAnalyticDef_42 (cd.zeta m y (Fin.castAdd k i))

def absDef_304 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (j : Fin k) : ℂ :=
  complexAnalyticDef_42 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def computable_abs_exists_lem (D : ℕ) (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : CoreArithmeticNs2294 n k → ℕ → ℂ
  | Sum.inl i, e => (matrixLinearDef_678 (cd.matrixLinearDef_906 m y i) ^ 3) ^ e * discrAnalyticDef (cd.matrixLinearDef_906 m y i) ^ (D - e)
  | Sum.inr j, e => cd.absDef_304 m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def sumDef_10 (D : ℕ) (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : CoreArithmeticNs2294 n k → ℂ
  | Sum.inl i => discrAnalyticDef (cd.matrixLinearDef_906 m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.absDef_304 m y j ^ D

def mvpolyPolySuppDef_56 (F : MvPolynomial (CoreArithmeticNs2294 n k) ℂ) (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.computable_abs_exists_lem F.totalDegree m y v (d v)

def mvpolyPolyAbsDef_50 : MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066 → ℕ → X cd.PolynomialRingsNs1072 cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.matrixLinearDef_490 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.mvpolyPolySuppDef_56 F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.matrixLinearDef_490 m y (Sum.inl (e, 0, 0)) * cd.sumDef_46 m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.matrixLinearDef_490 m y (Sum.inl (e, 0, 1)) - cd.sumDef_46 m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.matrixLinearDef_490 m y (Sum.inl (e, 1, 0)) * cd.sumDef_46 m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.matrixLinearDef_490 m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.sumDef_46 m y.1 (Fin.natAdd n j) - cd.matrixLinearDef_490 m y (Sum.inr l)

def MatrixLinearNs718 : MatrixLinearNs70 (mvpolyPolyDef_1368 cd.pr cd.PolynomialRingsNs1066 cd.T cd.a) where
  PolynomialRingsNs1072 := cd.PolynomialRingsNs1072
  ℓ := cd.ℓ
  val_fld_2394 := cd.ℓ
  sum_le_lem_288 := Fintype.card (MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066)
  emb := cd.IsCoreArithmeticEqPred10
  combinatoricsGraphDef_260 := cd.matrixLinearDef_490
  zeta := cd.zeta
  f := fun q => cd.mvpolyPolyAbsDef_50 ((Fintype.equivFin (MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066)).symm q)
  h := cd.matrixLinearDef_1242
  eg := fun e => cd.matrixLinearDef_1608 (Sum.inl e)
  matrixLinearDef_936 := cd.matrixLinearDef_936
  MatrixLinearNs898 := cd.μ'

theorem matrix_linear_eq_lem_7110 (m : ℕ) (x : X (n + k) 0) (p : AbsSumStruct2 c c' cd.s' cd.ℓ) :
    cd.prod_eq_of_matrix_sum_lem (cd.IsCoreArithmeticEqPred10 m x) p = cd.matrixLinearDef_1392 m x p := by
  simp [prod_eq_of_matrix_sum_lem, IsCoreArithmeticEqPred10]

theorem matrix_linear_ne_zero_lem_728 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem matrix_linear_eq_lem_9870 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.matrixLinearDef_490 m (cd.IsCoreArithmeticEqPred10 m x) = matrixLinearDef_836 (cd.g m x) := by
  funext e
  have val_fld_2864 := cd.matrix_linear_ne_zero_lem_728 hT m
  simp only [matrixLinearDef_490, matrix_linear_eq_lem_7110, matrixLinearDef_1392, absDef_232, MvpolyPolyStruct54, matrixLinearDef_936, matrixLinearDef_836]
  field_simp
  ring

theorem sum_eq_lem_1172 (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.submoduleDef_8 m i + cd.prod_eq_of_matrix_sum_lem (cd.IsCoreArithmeticEqPred10 m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [matrix_linear_eq_lem_7110]
  simp only [matrixLinearDef_1392, absDef_232, MvpolyPolyStruct54, submoduleDef_8, matrixLinearDef_10]
  ring

theorem matrix_linear_eq_lem_3004 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.PolynomialRingsNs1206 m l + ((cd.T m : ℝ) : ℂ) * cd.prod_eq_of_matrix_sum_lem (cd.IsCoreArithmeticEqPred10 m x) (Sum.inr (Sum.inr l)) = cd.sumDef_212 x l := by
  have val_fld_2864 := cd.matrix_linear_ne_zero_lem_728 hT m
  rw [matrix_linear_eq_lem_7110]
  simp only [matrixLinearDef_1392, absDef_232, MvpolyPolyStruct54, PolynomialRingsNs1206, sumDef_212]
  field_simp
  ring

theorem sum_eq_lem_1276 (j : Fin (n + k)) (y : X cd.PolynomialRingsNs1072 cd.ℓ) :
    cd.matrixLinearDef_1552 j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem sum_eq_lem_152 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.sumDef_334 m j + cd.matrixLinearDef_1218 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, matrixLinearDef_1552, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem sum_eq_lem_814 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.submoduleDef_8 m i + cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, sum_eq_lem_1276, sumDef_334]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem sum_eq_lem_1724 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : cd.zeta m y = cd.sumDef_334 m + cd.submoduleZmodSubmoduleDef y := by
  funext j
  simp [zeta, submoduleZmodSubmoduleDef]

theorem matrix_linear_eq_of_sum_lem_42
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.IsCoreArithmeticEqPred10 m x) = x.1 := by
  funext j
  rw [sum_eq_lem_814]
  simp_rw [cd.sum_eq_lem_1172 m x]
  exact sum_eq_lem_672 cd.μ cd.μ' cd.κ cd.κ' h_exists_hyp_268 x.1 j

theorem matrix_linear_eq_lem_778 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.matrixLinearDef_1242 m (cd.IsCoreArithmeticEqPred10 m x) = cd.PolynomialRingsNs1206 m := by
  funext l
  have h1 := cd.matrix_linear_eq_lem_3004 hT m x l
  simp only [prod_eq_of_matrix_sum_lem] at h1
  show cd.sumDef_212 x l - ((cd.T m : ℝ) : ℂ) * (cd.IsCoreArithmeticEqPred10 m x).1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l))) = cd.PolynomialRingsNs1206 m l
  linear_combination -h1

theorem matrix_linear_eq_lem_7438 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (hh : cd.matrixLinearDef_1242 m y = cd.PolynomialRingsNs1206 m) :
    cd.sumDef_46 m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.PolynomialRingsNs1206 m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr i))) = cd.PolynomialRingsNs1206 m i at h1
    linear_combination h1
  rw [sum_eq_lem_152]
  simp only [sumDef_46, e]

theorem matrix_linear_eq_lem_10100 (x : Fin (n + k) → ℂ) (i : Fin n) : mvpolyPolyDef_626 x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [mvpolyPolyDef_626]

theorem mvpoly_poly_tot_deg_lt_lem (x : Fin (n + k) → ℂ) (j : Fin k) : mvpolyPolyDef_626 x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [mvpolyPolyDef_626]

theorem mvpoly_poly_tot_deg_eq_lem (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (CoreArithmeticNs2294 n k) ℂ)
    (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.mvpolyPolySuppDef_56 F m y = MvPolynomial.eval (subsetEqualIndicator (mvpolyPolyDef_626 (cd.zeta m y))) F *
      ∏ v, cd.sumDef_10 F.totalDegree m y v := by
  rw [mvpolyPolySuppDef_56, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := tot_deg_le_of_mvpoly_poly_lem_162 hd v
  rcases v with i | j
  · simp only [computable_abs_exists_lem, sumDef_10, subsetEqualIndicator, Sum.elim_inl, matrix_linear_eq_lem_10100, matrixLinearDef_906]
    have e1 : matrixLinearDef_678 (complexAnalyticDef_42 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      discr_eq_lem_14 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : discrAnalyticDef (complexAnalyticDef_42 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      discr_exp_norm_eq_lem_2 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have coeff_ne_zero_of_val_lem := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, TensorLiouvilleNs66.artinGaloisDef_834, dif_pos (h i), PolynomialRingsNs360.discrDef_12]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ coeff_ne_zero_of_val_lem)]
  · simp only [computable_abs_exists_lem, sumDef_10, subsetEqualIndicator, Sum.elim_inr, mvpoly_poly_tot_deg_lt_lem, absDef_304]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : complexAnalyticDef_42 (cd.zeta m y (Fin.natAdd n j)) *
          complexAnalyticDef_42 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← matrix_linear_ne_zero_lem_542]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [complexAnalyticDef_42]
      generalize complexAnalyticDef_42 (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize complexAnalyticDef_42 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem matrix_linear_ne_zero_lem_726 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : CoreArithmeticNs2294 n k) : cd.sumDef_10 D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [sumDef_10, matrixLinearDef_906]
    rw [discr_exp_norm_eq_lem_2 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [sumDef_10]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (sum_ne_zero_lem_58 _)

end MatrixLinearNs1998

namespace MatrixLinearNs1998

variable {n k c c' : ℕ} (cd : MatrixLinearNs1998 n k c c')

def IsMvpolyPolyEqZeroPred26 (m : ℕ) (x : X (n + k) 0) : Prop :=
  IsMvpolyPolyPropPred72 cd.pr cd.PolynomialRingsNs1066 (cd.T m) (cd.a m) (cd.g m x) (mvpolyPolyDef_626 x.1) ∧
    ∀ e, MvPolynomial.eval (matrixLinearDef_836 (cd.g m x)) (cd.Pm e m) = 0

def ArtinGaloisNs1088 (S' : ArtinGaloisNs56 (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.IsMvpolyPolyEqZeroPred26 m x

theorem card_iff_lem_34 {S' : ArtinGaloisNs56 (n + k) 0} {m : ℕ} {y : X cd.PolynomialRingsNs1072 cd.ℓ} :
    y ∈ cd.MatrixLinearNs718.CombinatoricsGraphNs800 S' m ↔ ∃ x ∈ S' m, cd.IsCoreArithmeticEqPred10 m x = y := by
  simp only [MatrixLinearNs70.CombinatoricsGraphNs800, MatrixLinearNs718]
  exact Finset.mem_image

theorem matrix_linear_prop_lem_1714 {S' : ArtinGaloisNs56 (n + k) 0} {P : ℕ → X cd.PolynomialRingsNs1072 cd.ℓ → Prop}
    (h : ArtinGaloisNs2186 S' (fun m x => P m (cd.IsCoreArithmeticEqPred10 m x))) : ArtinGaloisNs2186 (cd.MatrixLinearNs718.CombinatoricsGraphNs800 S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.card_iff_lem_34.1 hy
    exact hm x hx

theorem matrix_linear_eq_of_sum_lem_56 (hT : ∀ m, 1 ≤ cd.T m)
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.sumDef_46 m (cd.IsCoreArithmeticEqPred10 m x).1 = x.1 := by
  rw [cd.matrix_linear_eq_lem_7438 m _ (cd.matrix_linear_eq_lem_778 hT m x), cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268]

theorem matrix_linear_eq_zero_of_sum_lem_6 (hT : ∀ m, 1 ≤ cd.T m)
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : ArtinGaloisNs56 (n + k) 0)
    (matrix_linear_exists_lem_288 : ∀ᶠ m in PolynomialRingsNs2228, cd.ArtinGaloisNs1088 S' m) (G : MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066) :
    ArtinGaloisNs2186 S' (fun m x => cd.mvpolyPolyAbsDef_50 G m (cd.IsCoreArithmeticEqPred10 m x) = 0) := by
  filter_upwards [matrix_linear_exists_lem_288] with m hm x hx
  obtain ⟨IsConvexMeasureExistsPred82, hP⟩ := hm.2 x hx
  obtain ⟨⟨h_le_hyp_6126, hIm, h_step_hyp_18170, matrixLinearDef_1242⟩, -, -, -, -⟩ := IsConvexMeasureExistsPred82
  rcases G with e | F | e | l
  · simp only [mvpolyPolyAbsDef_50]
    rw [cd.matrix_linear_eq_lem_9870 hT]
    exact hP e
  · simp only [mvpolyPolyAbsDef_50]
    have core_arithmetic_eq_of_has_deriv_lem : ∀ i, 0 < (cd.zeta m (cd.IsCoreArithmeticEqPred10 m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268]
      have := hIm i
      rwa [matrix_linear_eq_lem_10100] at this
    rw [cd.mvpoly_poly_tot_deg_eq_lem hsq F.1 m _ core_arithmetic_eq_of_has_deriv_lem, cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268, h_le_hyp_6126 F.1 F.2, zero_mul]
  · simp only [mvpolyPolyAbsDef_50]
    rw [cd.matrix_linear_eq_of_sum_lem_56 hT h_exists_hyp_268, cd.matrix_linear_eq_lem_9870 hT]
    have hM := (h_step_hyp_18170 e).2.1
    simp only [mvpolyPolyDef_420, matrix_linear_eq_lem_10100] at hM
    linear_combination hM
  · simp only [mvpolyPolyAbsDef_50]
    rw [cd.matrix_linear_eq_of_sum_lem_56 hT h_exists_hyp_268, cd.matrix_linear_eq_lem_9870 hT]
    have hL := matrixLinearDef_1242 l
    simp only [mvpoly_poly_tot_deg_lt_lem] at hL
    linear_combination hL

theorem sum_eq_lem_2336 (m : ℕ) (y : X cd.PolynomialRingsNs1072 cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.sumDef_334 m j +
      (((cd.sq j : ℚ) : ℂ) • cd.matrixLinearDef_1218 j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [sum_eq_lem_152, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrix_linear_prop_of_norm_sum_lem_4 (h_step_hyp_62540 : IsTendstoEqPred14) (h1b : IsTendstoEqPred10) (h_step_hyp_59336 : IsTendstoEqPred12) (h_step_hyp_19634 : IsTendstoEqPred16) (h_step_hyp_26376 : TensorLiouvilleNs66.GL.MatrixLinearNs1090 cd.T)
    (hq : TensorLiouvilleNs66.GL.IsAnalyticNormSumEventuallyPred) (S'' : ArtinGaloisNs56 cd.PolynomialRingsNs1072 cd.ℓ) (hbase : Base cd.T S'')
    (h_step_hyp_3080 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in PolynomialRingsNs2228, ‖complexAnalyticDef_42 (cd.sumDef_334 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      ArtinGaloisNs2186 S'' (fun m y => MatrixLinearNs1324 cd.T m < (cd.sumDef_334 m (Fin.castAdd k i) + cd.matrixLinearDef_1218 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (h_step_hyp_2028 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      ArtinGaloisNs2186 S'' (fun m y => MatrixLinearNs1324 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (IsPolyCoeffNatDegLePred6 : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066) :
    IsCoreArithmeticExistsPred364 cd.T S'' (cd.mvpolyPolyAbsDef_50 G) := by
  have hT := h_step_hyp_26376.1
  have h_prime_mem_hyp_6 : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (h_step_hyp_26376.2 m)
  have sum_mem_lem_1264 : ∀ p, IsCoreArithmeticExistsPred364 cd.T S'' (fun _ y => cd.prod_eq_of_matrix_sum_lem y p) := fun p => matrix_linear_eq_of_tendsto_lem h_step_hyp_19634 hT (cd.matrixLinearDef_1608 p)
  have aG : ∀ e, IsCoreArithmeticExistsPred364 cd.T S'' (fun m y => cd.matrixLinearDef_490 m y e) := fun e =>
    matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT (matrix_linear_eq_of_tendsto_lem_4 h_step_hyp_59336 h_step_hyp_19634 hT _) (matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT _ (sum_mem_lem_1264 _))
  have galoisPrimeDef_2 : ∀ j, IsCoreArithmeticExistsPred364 cd.T S'' (fun _ y => cd.matrixLinearDef_1218 j y.1) := fun j =>
    tendsto_eq_lem_192 (sum_mem_of_tendsto_lem_2 h_step_hyp_62540 h_step_hyp_59336 h_step_hyp_19634 hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl i)))
      fun i _ => matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (sum_mem_lem_1264 _)) (by funext m y; rfl)
  have IsAbsEqZeroPred22 : ∀ j, IsCoreArithmeticExistsPred364 cd.T S'' (fun m y => cd.sumDef_46 m y.1 j) := by
    intro j
    refine tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT (matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT (matrix_linear_eq_of_tendsto_lem_4 h_step_hyp_59336 h_step_hyp_19634 hT
      (fun m => cd.sumDef_334 m j)) (galoisPrimeDef_2 j)) (sum_mem_of_tendsto_lem_2 h_step_hyp_62540 h_step_hyp_59336 h_step_hyp_19634 hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.PolynomialRingsNs1206 m i + ((cd.T m : ℝ) : ℂ) *
          cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inr i))))
        fun i _ => matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT (matrix_linear_eq_of_tendsto_lem_4 h_step_hyp_59336 h_step_hyp_19634 hT (fun m => cd.PolynomialRingsNs1206 m i))
            (matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT (fun m => ((cd.T m : ℝ) : ℂ)) (sum_mem_lem_1264 _))))) ?_
    funext m y
    rfl
  have abs_le_lem_1766 : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      IsCoreArithmeticExistsPred364 cd.T S'' (fun m y => φ (cd.matrixLinearDef_906 m y i)) := by
    intro φ hφ i
    refine tendsto_eq_lem_192 (hq cd.PolynomialRingsNs1072 cd.ℓ cd.T h_step_hyp_26376 S'' hbase (fun m => cd.sumDef_334 m (Fin.castAdd k i))
      (cd.matrixLinearDef_1218 (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (h_step_hyp_3080 i)) ?_
    funext m y
    rw [matrixLinearDef_906, sum_eq_lem_152]
  have IsAbsLePred194 : ∀ j, IsCoreArithmeticExistsPred364 cd.T S'' (fun m y => cd.absDef_304 m y j) := by
    intro j
    rcases h_step_hyp_2028 j with h0 | h1
    · refine tendsto_eq_lem_192 (matrix_linear_eq_lem_13898 h_prime_mem_hyp_6 (fun m => complexAnalyticDef_42 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.sumDef_334 m (Fin.natAdd n j))) (fun m => sum_ne_zero_lem_58 _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.matrixLinearDef_1218 (Fin.natAdd n j))) ?_
      funext m y
      rw [absDef_304, cd.sum_eq_lem_2336, ← matrix_linear_ne_zero_lem_542]
      congr 1
      simp [h0]
    · have h_diff_on_diff_eventually_hyp : ArtinGaloisNs2186 S'' (fun m y => MatrixLinearNs1324 cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.sumDef_334 m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.matrixLinearDef_1218 (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : MatrixLinearNs1324 cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.sum_eq_lem_2336] at h2
        exact h2
      refine tendsto_eq_lem_192 (hq cd.PolynomialRingsNs1072 cd.ℓ cd.T h_step_hyp_26376 S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.sumDef_334 m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.matrixLinearDef_1218 (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr h_diff_on_diff_eventually_hyp)) ?_
      funext m y
      rw [absDef_304, cd.sum_eq_lem_2336]
      rfl
  rcases G with e | F | e | l
  · exact tendsto_eq_lem_192 (mvpoly_poly_eq_lem_1338 h_step_hyp_62540 h1b h_step_hyp_59336 h_step_hyp_19634 hT (fun e' m y => cd.matrixLinearDef_490 m y e') aG
      (fun m => cd.Pm e m) δ (fun m => IsPolyCoeffNatDegLePred6 e m)) (by funext m y; rfl)
  · refine sum_mem_of_tendsto_lem_2 h_step_hyp_62540 h_step_hyp_59336 h_step_hyp_19634 hT _ _ fun d _ => matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT _ ?_
    refine prod_mem_of_tendsto_lem h1b h_step_hyp_19634 hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_10 h1b hT (matrix_linear_eq_of_tendsto_lem_8 h1b h_step_hyp_19634 hT
        (matrix_linear_eq_of_tendsto_lem_8 h1b h_step_hyp_19634 hT (abs_le_lem_1766 matrixLinearDef_678 diff_on_diff_analytic_eq_lem i) 3) _) (matrix_linear_eq_of_tendsto_lem_8 h1b h_step_hyp_19634 hT (abs_le_lem_1766 discrAnalyticDef discr_diff_on_diff_eq_lem i) _))
        (by funext m y; rfl)
    · exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_8 h1b h_step_hyp_19634 hT (IsAbsLePred194 j) _) (by funext m y; rfl)
  · exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_6 h_step_hyp_62540 h_step_hyp_59336 hT (matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT
      (matrix_linear_eq_of_tendsto_lem_10 h1b hT (aG _) (IsAbsEqZeroPred22 _)) (aG _))
      (matrix_linear_eq_of_tendsto_lem_10 h1b hT (IsAbsEqZeroPred22 _) (matrix_linear_eq_of_tendsto_lem_14 h_step_hyp_62540 hT (matrix_linear_eq_of_tendsto_lem_10 h1b hT (aG _) (IsAbsEqZeroPred22 _)) (aG _))))
      (by funext m y; rfl)
  · exact tendsto_eq_lem_192 (matrix_linear_eq_of_tendsto_lem_6 h_step_hyp_62540 h_step_hyp_59336 hT (sum_mem_of_tendsto_lem_2 h_step_hyp_62540 h_step_hyp_59336 h_step_hyp_19634 hT Finset.univ _
      fun j _ => matrix_linear_eq_of_tendsto_lem_2 h_step_hyp_59336 hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (IsAbsEqZeroPred22 _)) (aG _))
      (by funext m y; rfl)

end MatrixLinearNs1998

namespace MatrixLinearNs1998

variable {n k c c' : ℕ} (cd : MatrixLinearNs1998 n k c c')

def absSumDef_12 : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def IsAbsSumLePred8 : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem matrix_linear_le_lem_2318 : 0 ≤ cd.absSumDef_12 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_le_lem_22 : 0 ≤ cd.IsAbsSumLePred8 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_abs_sum_le_lem_22 (j : Fin (n + k)) (t : Fin cd.PolynomialRingsNs1072 → ℂ) : ‖cd.matrixLinearDef_1218 j t‖ ≤ cd.absSumDef_12 * ‖t‖ := by
  have h1 : ‖cd.matrixLinearDef_1218 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.matrixLinearDef_1608 (Sum.inr (Sum.inl i)))‖ := norm_abs_sum_le_lem_20 (cd.κ j) _
  have h2 : ‖fun i => t (cd.matrixLinearDef_1608 (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.matrixLinearDef_1218 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.absSumDef_12 * ‖t‖ := mul_le_mul_of_nonneg_right (abs_sum_le_lem_224 cd.κ j) (norm_nonneg _)

theorem norm_sum_le_lem_54 (j : Fin (n + k)) (y : X cd.PolynomialRingsNs1072 cd.ℓ) : ‖cd.matrixLinearDef_1552 j y‖ ≤ (cd.absSumDef_12 + cd.IsAbsSumLePred8) * ‖y‖ := by
  have e : cd.matrixLinearDef_1552 j y = cd.matrixLinearDef_1218 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.norm_abs_sum_le_lem_22 j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.IsAbsSumLePred8 * ‖y.2‖ :=
    (norm_abs_sum_le_lem_20 (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (abs_sum_le_lem_224 cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.matrixLinearDef_1218 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.matrixLinearDef_1218 j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.absSumDef_12 * ‖y.1‖ + cd.IsAbsSumLePred8 * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.absSumDef_12 * ‖y‖ + cd.IsAbsSumLePred8 * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.matrix_linear_le_lem_2318)
        (mul_le_mul_of_nonneg_left h4 cd.norm_le_lem_22)
    _ = (cd.absSumDef_12 + cd.IsAbsSumLePred8) * ‖y‖ := by ring

theorem tendsto_norm_eventually_lem_2 (y : X cd.PolynomialRingsNs1072 cd.ℓ) : ‖cd.submoduleZmodSubmoduleDef y‖ ≤ (cd.absSumDef_12 + cd.IsAbsSumLePred8) * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.matrix_linear_le_lem_2318 cd.norm_le_lem_22)
    (norm_nonneg _))).2 fun j => cd.norm_sum_le_lem_54 j y

theorem norm_eventually_of_tendsto_lem (h_tendsto_hyp_58 : Tendsto cd.T PolynomialRingsNs2228 atTop) :
    ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ (h_step_hyp_4124 : Fin (n + k) → ℂ) (abelianHeightsDef_72 : X cd.PolynomialRingsNs1072 cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = h_step_hyp_4124 + abelianHeightsDef_72 x) ∧ ∀ x, ‖abelianHeightsDef_72 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [h_tendsto_hyp_58.eventually_ge_atTop (cd.absSumDef_12 + cd.IsAbsSumLePred8)] with m hm
  refine ⟨cd.sumDef_334 m, cd.submoduleZmodSubmoduleDef, fun x => cd.sum_eq_lem_1724 m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.tendsto_norm_eventually_lem_2 x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem matrix_linear_prop_of_sum_lem_12
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.IsCoreArithmeticEqPred10 m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268 m x, ← cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268 m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem sum_eq_of_lin_indep_submodule_lem_2 (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.PolynomialRingsNs1072 cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [sum_eq_lem_814]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.submoduleDef_8 m k + cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.submoduleDef_8 m k + cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [sum_eq_lem_250 (fun j => cd.μ' i j) cd.κ (fun k => cd.submoduleDef_8 m k + cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl k))),
    sum_eq_lem_250 (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := sum_eq_zero_of_lin_indep_submodule_lem cd.μ cd.μ' cd.κ cd.κ' Λ hli mvpoly_poly_submodule_exists_lem_6 h_exists_hyp_268 hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem matrix_linear_eq_of_cont_lem_16 (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.PolynomialRingsNs1072 cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.PolynomialRingsNs1072 cd.ℓ => cd.zeta m y j) = fun y => cd.sumDef_334 m j + cd.matrixLinearDef_1552 j y := rfl
  rw [this]
  exact continuous_const.add (cd.matrixLinearDef_1552 j).continuous_of_finiteDimensional

theorem matrix_linear_eq_of_cont_lem (m : ℕ) (e : MatrixLinearStruct310 c c') :
    Continuous fun y : X cd.PolynomialRingsNs1072 cd.ℓ => cd.matrixLinearDef_490 m y e := by
  have : (fun y : X cd.PolynomialRingsNs1072 cd.ℓ => cd.matrixLinearDef_490 m y e) =
      fun y => ((cd.matrixLinearDef_936 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.matrixLinearDef_1608 (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem matrix_linear_eventually_lem_70 (hT : ∀ m, 1 ≤ cd.T m) (S' : ArtinGaloisNs56 (n + k) 0) :
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ cd.MatrixLinearNs718.CombinatoricsGraphNs800 S' m, ∀ x' ∈ cd.MatrixLinearNs718.CombinatoricsGraphNs800 S' m, cd.MatrixLinearNs718.h m x = cd.MatrixLinearNs718.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.card_iff_lem_34.1 hy
  obtain ⟨x', -, rfl⟩ := cd.card_iff_lem_34.1 hy'
  show cd.matrixLinearDef_1242 m (cd.IsCoreArithmeticEqPred10 m x) = cd.matrixLinearDef_1242 m (cd.IsCoreArithmeticEqPred10 m x')
  rw [cd.matrix_linear_eq_lem_778 hT, cd.matrix_linear_eq_lem_778 hT]

theorem norm_le_lem_288 (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∀ x x' : X cd.PolynomialRingsNs1072 cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.matrixLinearDef_1242 m x - cd.matrixLinearDef_1242 m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have val_fld_5822 := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have core_arithmetic_exists_lem_718 : y.2 - y'.2 = w.2 := rfl
  have h_step_hyp_18508 : cd.matrixLinearDef_1242 m y - cd.matrixLinearDef_1242 m y' = cd.matrixLinearDef_1242 m w := by rw [hw, map_sub]
  rw [hw1, core_arithmetic_exists_lem_718, h_step_hyp_18508]
  have h_le_hyp_8126 : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.matrixLinearDef_1242 m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.matrixLinearDef_1242 m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.matrixLinearDef_1242 m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.matrixLinearDef_1242 m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.matrixLinearDef_1242 m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, h_le_hyp_8126]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have core_arithmetic_eq_lem_15176 : ‖w.2‖ ≤ ‖cd.matrixLinearDef_1242 m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.matrixLinearDef_1242 m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right val_fld_5822 ha]

theorem matrix_linear_eq_zero_lem_760 {m : ℕ} {y : X cd.PolynomialRingsNs1072 cd.ℓ} (hf : ∀ i, cd.MatrixLinearNs718.f i m y = 0) (G : MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066) :
    cd.mvpolyPolyAbsDef_50 G m y = 0 := by
  have := hf (Fintype.equivFin (MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066) G)
  simpa [MatrixLinearNs718] using this

end MatrixLinearNs1998

namespace MatrixLinearNs1998

variable {n k c c' : ℕ} (cd : MatrixLinearNs1998 n k c c')

theorem matrix_linear_eventually_of_sum_lem (hT : ∀ m, 1 ≤ cd.T m)
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : ArtinGaloisNs56 (n + k) 0)
    (matrix_linear_exists_lem_288 : ∀ᶠ m in PolynomialRingsNs2228, cd.ArtinGaloisNs1088 S' m) :
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ cd.MatrixLinearNs718.CombinatoricsGraphNs800 S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.MatrixLinearNs718.f i m x = 0) →
      cd.MatrixLinearNs718.h m x = cd.MatrixLinearNs718.h m x₀ →
        (mvpolyPolyDef_1368 cd.pr cd.PolynomialRingsNs1066 cd.T cd.a).PolynomialRingsNs756 m (cd.MatrixLinearNs718.combinatoricsGraphDef_260 m x) (cd.MatrixLinearNs718.zeta m x) := by
  filter_upwards [matrix_linear_exists_lem_288] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.card_iff_lem_34.1 hy₀
  obtain ⟨IsConvexMeasureExistsPred82, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, h_step_hyp_18170, -⟩, -, -, -, -⟩ := IsConvexMeasureExistsPred82
  have h_step_hyp_21172 := cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268 m x
  have hg0 := cd.matrix_linear_eq_lem_9870 hT m x
  have h_eventually_hyp_62 : ∀ᶠ y in 𝓝 (cd.IsCoreArithmeticEqPred10 m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.IsCoreArithmeticEqPred10 m x) (Fin.castAdd k i)).im := by
      rw [h_step_hyp_21172]
      have := hIm i
      rwa [matrix_linear_eq_lem_10100] at this
    exact ((Complex.continuous_im.comp (cd.matrix_linear_eq_of_cont_lem_16 m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.IsCoreArithmeticEqPred10 m x), ∀ e : Fin c,
      cd.matrixLinearDef_490 m y (Sum.inl (e, 0, 0)) * cd.matrixLinearDef_490 m y (Sum.inl (e, 1, 1)) -
        cd.matrixLinearDef_490 m y (Sum.inl (e, 0, 1)) * cd.matrixLinearDef_490 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.matrixLinearDef_490 m y (Sum.inl (e, 0, 0)) * cd.matrixLinearDef_490 m y (Sum.inl (e, 1, 1)) -
        cd.matrixLinearDef_490 m y (Sum.inl (e, 0, 1)) * cd.matrixLinearDef_490 m y (Sum.inl (e, 1, 0)) :=
      ((cd.matrix_linear_eq_of_cont_lem m _).mul (cd.matrix_linear_eq_of_cont_lem m _)).sub
        ((cd.matrix_linear_eq_of_cont_lem m _).mul (cd.matrix_linear_eq_of_cont_lem m _))
    have h0 : cd.matrixLinearDef_490 m (cd.IsCoreArithmeticEqPred10 m x) (Sum.inl (e, 0, 0)) * cd.matrixLinearDef_490 m (cd.IsCoreArithmeticEqPred10 m x) (Sum.inl (e, 1, 1)) -
        cd.matrixLinearDef_490 m (cd.IsCoreArithmeticEqPred10 m x) (Sum.inl (e, 0, 1)) * cd.matrixLinearDef_490 m (cd.IsCoreArithmeticEqPred10 m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (h_step_hyp_18170 e).1
    exact hc.continuousAt.eventually_ne h0
  have h_eventually_hyp_134 : ∀ᶠ y in 𝓝 (cd.IsCoreArithmeticEqPred10 m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.matrixLinearDef_490 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.matrixLinearDef_490 m (cd.IsCoreArithmeticEqPred10 m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (h_step_hyp_18170 e).2.2 he
      exact ((cd.matrix_linear_eq_of_cont_lem m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [h_eventually_hyp_62, h_det, h_eventually_hyp_134] with y core_arithmetic_eq_of_has_deriv_lem diff_det_eq_of_matrix_lem_6 abs_eq_lem_1044 hf hh
  have hfG := cd.matrix_linear_eq_zero_lem_760 hf
  change cd.matrixLinearDef_1242 m y = cd.matrixLinearDef_1242 m (cd.IsCoreArithmeticEqPred10 m x) at hh
  have hzf : cd.sumDef_46 m y.1 = cd.zeta m y := cd.matrix_linear_eq_lem_7438 m y (hh.trans (cd.matrix_linear_eq_lem_778 hT m x))
  show IsMvpolyPolyPropPred208 cd.pr cd.PolynomialRingsNs1066 (cd.a m) (cd.matrixLinearDef_490 m y) (mvpolyPolyDef_626 (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨diff_det_eq_of_matrix_lem_6 e, ?_, abs_eq_lem_1044 e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [mvpolyPolyAbsDef_50] at h1
    rw [cd.mvpoly_poly_tot_deg_eq_lem hsq F m y core_arithmetic_eq_of_has_deriv_lem] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.matrix_linear_ne_zero_lem_726 m y core_arithmetic_eq_of_has_deriv_lem _ v)
  · rw [matrix_linear_eq_lem_10100]
    exact core_arithmetic_eq_of_has_deriv_lem i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [mvpolyPolyAbsDef_50] at h2
    rw [hzf] at h2
    simp only [mvpolyPolyDef_420, matrix_linear_eq_lem_10100]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [mvpolyPolyAbsDef_50] at h3
    rw [hzf] at h3
    simp only [mvpoly_poly_tot_deg_lt_lem]
    linear_combination h3

theorem matrix_linear_prop_of_lin_indep_submodule_lem_10 (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_exists_hyp_268 : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun h_step_hyp_11860 : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + h_step_hyp_11860.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * h_step_hyp_11860.2 i)
    (S' : ArtinGaloisNs56 (n + k) 0) :
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ cd.MatrixLinearNs718.CombinatoricsGraphNs800 S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.MatrixLinearNs718.f i m x = 0) →
      cd.MatrixLinearNs718.h m x = cd.MatrixLinearNs718.h m x₀ → cd.MatrixLinearNs718.combinatoricsGraphDef_260 m x = cd.MatrixLinearNs718.combinatoricsGraphDef_260 m x₀ →
        cd.MatrixLinearNs718.zeta m x = cd.MatrixLinearNs718.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.matrixLinearDef_1242 m y = cd.matrixLinearDef_1242 m y₀ at hh
  change cd.matrixLinearDef_490 m y = cd.matrixLinearDef_490 m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have val_fld_2864 := cd.matrix_linear_ne_zero_lem_728 hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.sum_eq_of_lin_indep_submodule_lem_2 Λ hli mvpoly_poly_submodule_exists_lem_6 h_exists_hyp_268 hcomp m y, cd.sum_eq_of_lin_indep_submodule_lem_2 Λ hli mvpoly_poly_submodule_exists_lem_6 h_exists_hyp_268 hcomp m y₀, hz]
  have hτ : (fun i => cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl i))) = fun i => cd.prod_eq_of_matrix_sum_lem y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.submoduleDef_8 m) (fun i => cd.prod_eq_of_matrix_sum_lem y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.prod_eq_of_matrix_sum_lem y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.sum_eq_lem_814 m y j
        have e2 := cd.sum_eq_lem_814 m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.matrixLinearDef_1608.surjective q
    change cd.prod_eq_of_matrix_sum_lem y p = cd.prod_eq_of_matrix_sum_lem y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [matrixLinearDef_490] at this
      exact mul_left_cancel₀ val_fld_2864 (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ val_fld_2864 (sub_right_injective this)
  exact Prod.ext h1 h2

end MatrixLinearNs1998

theorem norm_abs_le_of_mvpoly_poly_lem_2 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : MatrixLinearStruct310 c c' → ℤ} {y : Fin (n + k) → ℂ} (h : IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T a d (mvpolyPolyDef_626 y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [mvpolyPolyDef_626, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_124 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : ArtinGaloisNs56 (n + k) 0} {g : ℕ → X (n + k) 0 → MatrixLinearStruct310 c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (val_fld_5822 : ∀ m, 1 ≤ T m) (h_eq_hyp_7670 : ArtinGaloisNs2186 S (fun m x => IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 (T m) (a m) (g m x) (mvpolyPolyDef_626 x.1)))
    (hμ : ∀ i, μ i ∈ TensorLiouvilleNs66.GL.Loc T S) (p : AbsSumStruct2 c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖MvpolyPolyStruct54 T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have h_le_hyp_342 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (val_fld_5822 m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [h_eq_hyp_7670] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have h_prime_mem_hyp_6 : 0 < T m := by linarith [val_fld_5822 m]
    simp only [MvpolyPolyStruct54, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_prime_mem_hyp_6]
    exact ((div_le_one h_prime_mem_hyp_6).2 hb).trans (h_le_hyp_342 m)
  · have hL : μ i ∈ TensorLiouvilleNs66.GL.IsSubmoduleAbsSumEventuallyPred T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, h_eq_hyp_7670] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have IsConvexMeasureExistsPred82 := hr x hx
    simp only [MvpolyPolyStruct54]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have core_arithmetic_eq_of_has_deriv_lem_2 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have core_arithmetic_eq_of_has_deriv_lem : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (norm_abs_le_of_mvpoly_poly_lem_2 IsConvexMeasureExistsPred82 j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [h_le_hyp_342 m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := h_le_hyp_342 m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [h_eq_hyp_7670] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have h_prime_mem_hyp_6 : 0 < T m := by linarith [val_fld_5822 m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg h_prime_mem_hyp_6.le).2 fun j => (norm_abs_le_of_mvpoly_poly_lem_2 (hm x hx) j).1
    simp only [MvpolyPolyStruct54, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_prime_mem_hyp_6, div_le_iff₀ h_prime_mem_hyp_6]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          norm_abs_sum_le_lem_20 _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (h_le_hyp_342 m)) h_prime_mem_hyp_6.le

theorem matrix_linear_eq_lem_11294 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyEqPred82 := by
  intro hcell hq artin_galois_eq_lem_1764 h_step_hyp_62540 h1b h_step_hyp_59336 h_step_hyp_19634 h_step_hyp_51384 pf pc n k c c' pr PolynomialRingsNs1066 T a S g σ h_step_hyp_26376 h_step_hyp_52782 val_fld_6034 hσ h_step_hyp_25610
    h_step_hyp_54720 Pm δ IsPolyCoeffNatDegLePred6 h_step_hyp_1450
  obtain ⟨s', ℓ, μ, μ', κ, κ', polynomial_rings_eq_lem_5442, hli, mvpoly_poly_submodule_exists_lem_6, h_exists_hyp_268, h_le_hyp_8318, hcomp, h_inj_hyp_122⟩ :=
    artin_galois_eq_lem_1764 (n + k) (TensorLiouvilleNs66.GL.Loc T S)
  have val_fld_5822 : ∀ m, 1 ≤ T m := h_step_hyp_26376.2
  have h_tendsto_hyp_58 : Tendsto T PolynomialRingsNs2228 atTop := h_step_hyp_26376.1
  have hμ : ∀ i, μ i ∈ TensorLiouvilleNs66.GL.Loc T S := fun i => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_eq_hyp_7670 : ArtinGaloisNs2186 S (fun m x => IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 (T m) (a m) (g m x) (mvpolyPolyDef_626 x.1)) :=
    combinatorics_graph_eq_lem_1574 h_step_hyp_52782 (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, h_step_hyp_33912, val_fld_128, hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T h_step_hyp_26376 S
    (Fintype.card (AbsSumStruct2 c c' s' ℓ))
    (fun q => MvpolyPolyStruct54 T g μ μ' ((Fintype.equivFin (AbsSumStruct2 c c' s' ℓ)).symm q))
    (fun q => matrix_linear_prop_of_mvpoly_poly_lem_124 μ μ' val_fld_5822 h_eq_hyp_7670 hμ _) val_fld_6034
  let cd : MatrixLinearNs1998 n k c c' :=
    ⟨pr, PolynomialRingsNs1066, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have h_step_hyp_34550 : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have matrix_linear_exists_lem_288 : ∀ᶠ m in PolynomialRingsNs2228, cd.ArtinGaloisNs1088 S' m := by
    filter_upwards [hx0, h_eq_hyp_7670, Filter.eventually_all.2 h_step_hyp_1450] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.MatrixLinearNs718.CombinatoricsGraphNs800 S') := by
    refine ⟨η', val_fld_128, cd.matrix_linear_prop_lem_1714 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [val_fld_5822 m]) _)).2
      fun q => hm q x hx
  have h_step_hyp_3080 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in PolynomialRingsNs2228, ‖complexAnalyticDef_42 (cd.sumDef_334 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      ArtinGaloisNs2186 (cd.MatrixLinearNs718.CombinatoricsGraphNs800 S') (fun m y => MatrixLinearNs1324 cd.T m < (cd.sumDef_334 m (Fin.castAdd k i) +
        cd.matrixLinearDef_1218 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ TensorLiouvilleNs66.GL.Loc T S
    · left
      have hk := (h_le_hyp_8318 _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, h_eq_hyp_7670] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.sumDef_334 m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := sum_eq_lem_672 μ μ' κ κ' h_exists_hyp_268 (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have core_arithmetic_eq_of_has_deriv_lem := hz.2.2.2.2 i
      rw [MatrixLinearNs1998.matrix_linear_eq_lem_10100] at core_arithmetic_eq_of_has_deriv_lem
      exact norm_le_lem_854 _ core_arithmetic_eq_of_has_deriv_lem
    · right
      refine cd.matrix_linear_prop_lem_1714 ?_
      filter_upwards [core_arithmetic_prop_lem_3008 (h_step_hyp_54720 _ hj) hsub] with m hm x hx
      have h1 : MatrixLinearNs1324 T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [h_step_hyp_25610 i, one_mul] at h1
      show MatrixLinearNs1324 T m < (cd.sumDef_334 m (Fin.castAdd k i) + cd.matrixLinearDef_1218 (Fin.castAdd k i) (cd.IsCoreArithmeticEqPred10 m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.IsCoreArithmeticEqPred10 m x).2 l).im
      rw [← cd.sum_eq_lem_152 m (cd.IsCoreArithmeticEqPred10 m x) _, cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268 m x]
      exact h1
  have h_step_hyp_2028 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      ArtinGaloisNs2186 (cd.MatrixLinearNs718.CombinatoricsGraphNs800 S') (fun m y => MatrixLinearNs1324 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ TensorLiouvilleNs66.GL.Loc T S
    · exact Or.inl ((h_le_hyp_8318 _).1 hj)
    · right
      refine cd.matrix_linear_prop_lem_1714 ?_
      filter_upwards [core_arithmetic_prop_lem_3008 (h_step_hyp_54720 _ hj) hsub] with m hm x hx
      have h1 : MatrixLinearNs1324 T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show MatrixLinearNs1324 T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.IsCoreArithmeticEqPred10 m x) (Fin.natAdd n j)).im
      rw [cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268 m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, h_step_hyp_34550]
      exact h1
  refine ⟨S', cd.MatrixLinearNs718, hsub, h_step_hyp_33912, ?_, ?_⟩
  · exact {
      inj := fun m => cd.matrix_linear_prop_of_sum_lem_12 h_exists_hyp_268 m _
      base := hbase
      prop_fld_596 := fun q => cd.matrix_linear_prop_of_norm_sum_lem_4 h_step_hyp_62540 h1b h_step_hyp_59336 h_step_hyp_19634 h_step_hyp_26376 hq _ hbase h_step_hyp_3080 h_step_hyp_2028 δ IsPolyCoeffNatDegLePred6 _
      prop_fld_484 := fun q => cd.matrix_linear_prop_lem_1714 (cd.matrix_linear_eq_zero_of_sum_lem_6 val_fld_5822 h_exists_hyp_268 hsq S' matrix_linear_exists_lem_288 _)
      prop_fld_1592 := fun e => ⟨Fintype.equivFin (MvpolyPolyStruct290 c c' PolynomialRingsNs1066) (Sum.inl e), fun m x => by
        show cd.mvpolyPolyAbsDef_50 ((Fintype.equivFin (MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066)).symm
          (Fintype.equivFin (MvpolyPolyStruct290 c c' cd.PolynomialRingsNs1066) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      prop_fld_654 := fun m x _ => cd.matrix_linear_eq_lem_9870 val_fld_5822 m x
      prop_fld_1870 := fun m x _ => cd.matrix_linear_eq_of_sum_lem_42 h_exists_hyp_268 m x
      inj_fld := fun e e' h => Sum.inl_injective (cd.matrixLinearDef_1608.injective h)
      prop_fld_564 := fun m x e => rfl
      prop_fld_524 := cd.norm_eventually_of_tendsto_lem h_tendsto_hyp_58
      deriv_coeff_nat_deg_eq_lem_10 := fun m x => cd.sum_eq_of_lin_indep_submodule_lem_2 _ hli mvpoly_poly_submodule_exists_lem_6 h_exists_hyp_268 hcomp m x
      convex_measure_eq_lem_6880 := by
        show ℓ + Module.finrank ℚ (TensorLiouvilleNs66.GL.Loc T S) = n + k
        rw [← mvpoly_poly_submodule_exists_lem_6, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      prop_fld_1978 := fun h_ne_zero_hyp_520 hκ hm => hκ (hcomp h_ne_zero_hyp_520 hm)
      prop_fld_2002 := le_rfl
      prop_fld_1166 := cd.matrix_linear_eventually_lem_70 val_fld_5822 S'
      h_bound := fun _ => cd.norm_le_lem_288 val_fld_5822
      encode := cd.matrix_linear_eventually_of_sum_lem val_fld_5822 h_exists_hyp_268 hsq S' matrix_linear_exists_lem_288
      core_arithmetic_eq_lem_5498 := cd.matrix_linear_prop_of_lin_indep_submodule_lem_10 val_fld_5822 _ hli mvpoly_poly_submodule_exists_lem_6 h_exists_hyp_268 hcomp h_inj_hyp_122 S' }
  · unfold MatrixLinearNs70.IsMatrixLinearExistsPred478
    exact ⟨rfl, fun l => cd.matrixLinearDef_1608 (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearNs568
