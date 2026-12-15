import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs218MatrixLinear836

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearFrameNs2

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.MatrixLinearNs218

theorem sum_eq_lem_2064 {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem log_le_lem_244 {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div matrix_linear_exists_lem_1318 (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul matrix_linear_exists_lem_1318]
        congr 1
        push_cast
        ring

theorem mvpoly_poly_eq_lem_1078 {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem mvpoly_poly_tot_deg_le_lem_10 {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (φ : MvPolynomial σ ℂ) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = d i := mul_one _

theorem mvpoly_poly_subset_lem_2 {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v core_arithmetic_eq_lem_15176
  have h1 := MvPolynomial.vars_mul _ _ core_arithmetic_eq_lem_15176
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem mvpoly_poly_tot_deg_le_lem_144 {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

theorem matrix_linear_eq_lem_12216 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem matrix_linear_eq_lem_7604 {PolynomialRingsNs1072 ℓ : ℕ} (j : Fin PolynomialRingsNs1072) {u : ℂ → X PolynomialRingsNs1072 ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := matrix_linear_eq_lem_12216 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin PolynomialRingsNs1072 → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

section frame

variable {M : ArtinGaloisNs80} {T : ℕ → ℝ} {S : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {MatrixLinearNs718 : MatrixLinearNs70 M}

theorem matrix_linear_iff_lem_908 {S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ} {m : ℕ} {x : X M.K 0} :
    x ∈ MatrixLinearNs718.pull S S' m ↔ x ∈ S m ∧ MatrixLinearNs718.emb m x ∈ S' m := by
  unfold MatrixLinearNs70.pull
  exact Finset.mem_filter

theorem card_iff_lem_30 {m : ℕ} {y : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ} : y ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m ↔ ∃ x ∈ S m, MatrixLinearNs718.emb m x = y := by
  unfold MatrixLinearNs70.CombinatoricsGraphNs800
  exact Finset.mem_image

theorem card_mem_lem_22 (hF : MatrixLinearNs718.Spec T S g Λ Pm) (m : ℕ) : (MatrixLinearNs718.CombinatoricsGraphNs800 S m).card = (S m).card := by
  classical
  unfold MatrixLinearNs70.CombinatoricsGraphNs800
  convert Finset.card_image_of_injOn (hF.inj m)

theorem card_le_lem_808 {S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ} (hS' : ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S)) (m : ℕ) :
    (S' m).card ≤ (MatrixLinearNs718.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((MatrixLinearNs718.pull S S' m).image (MatrixLinearNs718.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := card_iff_lem_30.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (matrix_linear_iff_lem_908.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem complex_analytic_eq_lem_658 (hF : MatrixLinearNs718.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    matrixLinearDef_836 (g m x) e = (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg e) := by
  rw [← hF.prop_fld_654 m x hx]
  exact hF.prop_fld_564 m _ e

theorem sum_eq_lem_1788 (hF : MatrixLinearNs718.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin MatrixLinearNs718.ℓ) :
    (MatrixLinearNs718.emb m x).2 i = ∑ j, ((MatrixLinearNs718.MatrixLinearNs898 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.deriv_coeff_nat_deg_eq_lem_10 m (MatrixLinearNs718.emb m x), hF.prop_fld_1870 m x hx]

theorem abs_sum_le_lem_110 {n : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 n 0} {μ : Fin n → ℚ} :
    μ ∈ TensorLiouvilleNs66.GL.Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem complex_analytic_eq_lem_198 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolySubmoduleEqPred := by
  intro M T S g Λ Pm MatrixLinearNs718 hT hF
  refine ⟨fun hB => ?_, fun k h_step_hyp_48394 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (matrix_linear_iff_lem_908.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_mem_lem_22 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := card_iff_lem_30.mp hy
    intro i
    refine ⟨g m x (h_step_hyp_48394 i) - MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i), ?_⟩
    have h1 := complex_analytic_eq_lem_658 hF hx (h_step_hyp_48394 i)
    have h2 : matrixLinearDef_836 (g m x) (h_step_hyp_48394 i) = ((g m x (h_step_hyp_48394 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_lem_808 hS' m

theorem complex_analytic_eq_lem_1000 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolySubmoduleExistsPred14 := by
  intro M T S g Λ Pm MatrixLinearNs718 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • MatrixLinearNs718.MatrixLinearNs898 i, hF.prop_fld_1978 κ hκ, ?_⟩
  rw [abs_sum_le_lem_110]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, h_eq_hyp_450⟩ := matrix_linear_iff_lem_908.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (MatrixLinearNs718.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • MatrixLinearNs718.MatrixLinearNs898 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [sum_eq_lem_1788 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ h_eq_hyp_450
  rw [e1, sum_eq_lem_2064] at h3
  exact h3.trans (log_le_lem_244 (hT.2 m) hη)

theorem matrix_linear_eq_lem_10588 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolySubmoduleEventuallyPred2 := by
  intro M T S g Λ Pm MatrixLinearNs718 hT hF val_fld_1682 hl S' hS' h_step_hyp_56004
  set i0 : Fin MatrixLinearNs718.ℓ := ⟨0, hl⟩ with matrix_linear_eq_zero_lem_1390
  have coeff_ne_zero_of_val_lem : (Pi.single i0 (1 : ℚ) : Fin MatrixLinearNs718.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin MatrixLinearNs718.ℓ → ℚ) i • MatrixLinearNs718.MatrixLinearNs898 i) = MatrixLinearNs718.MatrixLinearNs898 i0 := by
    simp [Pi.single_apply]
  have core_arithmetic_eq_lem_15176 := hF.prop_fld_1978 _ coeff_ne_zero_of_val_lem
  rw [hs] at core_arithmetic_eq_lem_15176
  refine ⟨MatrixLinearNs718.MatrixLinearNs898 i0, core_arithmetic_eq_lem_15176, ?_⟩
  obtain ⟨C0, val_fld_5594⟩ := hF.h_bound val_fld_1682
  rw [abs_sum_le_lem_110]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [val_fld_5594, hF.prop_fld_1166, h_step_hyp_56004 C0] with m hb hc polynomial_rings_eq_lem_148
  obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := polynomial_rings_eq_lem_148
  rcases (S' m).eq_empty_or_nonempty with he | ⟨h_eq_hyp_3304, h_ne_zero_hyp_2016⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [matrix_linear_iff_lem_908, he] at hx
  refine ⟨(h_eq_hyp_3304.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := matrix_linear_iff_lem_908.mp hx
  have e0 : ∑ j, ((MatrixLinearNs718.MatrixLinearNs898 i0 j : ℚ) : ℝ) * (x.1 j).im = ((MatrixLinearNs718.emb m x).2 i0).im := by
    rw [sum_eq_lem_1788 hF hxS, sum_eq_lem_2064]
  rw [e0]
  have hh : MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) = MatrixLinearNs718.h m h_eq_hyp_3304 := hc _ (hS' m hy) _ (hS' m h_ne_zero_hyp_2016)
  have hb' := hb (MatrixLinearNs718.emb m x) h_eq_hyp_3304
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have core_arithmetic_eq_lem_1284 := matrix_linear_exists_lem_1318 _ hy
  have polynomial_rings_eq_lem_2624 := matrix_linear_exists_lem_1318 _ h_ne_zero_hyp_2016
  have val_fld_5822 : 1 ≤ T m := hT.2 m
  have h_lt_hyp_1728 : 0 < T m := by linarith
  have hd : ‖(MatrixLinearNs718.emb m x).1 - h_eq_hyp_3304.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(MatrixLinearNs718.emb m x).1 - h_eq_hyp_3304.1‖ = ‖((MatrixLinearNs718.emb m x).1 - t0) - (h_eq_hyp_3304.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(MatrixLinearNs718.emb m x).1 - t0‖ + ‖h_eq_hyp_3304.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have mvpoly_poly_tot_deg_le_lem_206 : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add h_lt_hyp_1728, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(MatrixLinearNs718.emb m x).2 - h_eq_hyp_3304.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos h_lt_hyp_1728 C0).le).trans mvpoly_poly_tot_deg_le_lem_206.le)
  have hi : |((MatrixLinearNs718.emb m x).2 i0).im - (h_eq_hyp_3304.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((MatrixLinearNs718.emb m x).2 - h_eq_hyp_3304.2) i0).trans hE)
  have h1 := Real.one_le_rpow val_fld_5822 hη.le
  linarith

theorem complex_analytic_eq_lem_94 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolySubmoduleEventuallyPred6 := by
  intro M T S g Λ Pm MatrixLinearNs718 hT hF k h_step_hyp_48394 matrix_eq_zero_lem_168 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_ne_zero_hyp_1506, h_eq_hyp_7670, h_step_hyp_8710⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_step_hyp_48394 i) - MvPolynomial.C ((MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_step_hyp_48394 i) - ((MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h_ne_zero_hyp_1506
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_step_hyp_48394
      (fun i => ((MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [mvpoly_poly_eq_lem_1078, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, matrix_eq_zero_lem_168.extend_apply, hcan]
  · intro v core_arithmetic_eq_lem_15176
    have h1 := MvPolynomial.vars_bind₁ σ G core_arithmetic_eq_lem_15176
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := mvpoly_poly_subset_lem_2 (h_step_hyp_48394 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (mvpoly_poly_tot_deg_le_lem_10 σ (fun i => mvpoly_poly_tot_deg_le_lem_144 _ _ _) G).trans h_eq_hyp_7670
  · intro x hx
    obtain ⟨hxS, h_eq_hyp_450⟩ := matrix_linear_iff_lem_908.mp hx
    rw [mvpoly_poly_eq_lem_1078, ← h_step_hyp_8710 _ h_eq_hyp_450]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, complex_analytic_eq_lem_658 hF hxS, hcan]

theorem complex_analytic_eq_lem_264 : TensorLiouvilleNs66.MatrixLinearNs218.ArtinGaloisNs678 := by
  intro M T S g Λ Pm MatrixLinearNs718 hF
  obtain ⟨C, hz⟩ := hF.prop_fld_524
  filter_upwards [hF.encode, hz] with m h_step_hyp_16682 h_norm_sum_le_hyp_2
  obtain ⟨h_step_hyp_4124, abelianHeightsDef_72, hζ, -⟩ := h_norm_sum_le_hyp_2
  intro x hx y hy hy0 matrix_linear_eq_of_mvpoly_poly_lem_12 hnc hH
  have hx' : MatrixLinearNs718.emb m x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (MatrixLinearNs718.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (y s), fun s => MatrixLinearNs718.zeta m (y s), ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e) = fun s =>
        (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (MatrixLinearNs718.eg e) :=
      funext fun s => hF.prop_fld_564 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (matrix_linear_eq_lem_7604 _ hy))
  · have e1 : (fun s => MatrixLinearNs718.zeta m (y s)) = fun s => h_step_hyp_4124 + abelianHeightsDef_72 (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (matrix_linear_eq_lem_12216 abelianHeightsDef_72 hy)
  · show MatrixLinearNs718.zeta m (y 0) = x.1
    rw [hy0, hF.prop_fld_1870 m x hx]
  · filter_upwards [ht.eventually (h_step_hyp_16682 _ hx'), matrix_linear_eq_of_mvpoly_poly_lem_12] with s h1 h2
    exact h1 h2.1 h2.2

end

end TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearFrameNs2
