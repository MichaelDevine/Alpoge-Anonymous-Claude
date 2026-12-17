import Mathlib
import Proofs.Scheme.SchemeMvpolyFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs667.SchemeMvpolyNs2

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.AuxNs667

theorem complex_sum_eq_lem_77 {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem log_le_lem_125 {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have aux_sym_9449 : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div aux_sym_9449 (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_9449]
        congr 1
        push_cast
        ring

theorem mvpoly_eval_of_complex_lem_10 {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem mvpoly_le_of_complex_lem {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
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

theorem mvpoly_complex_subset_lem_2 {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v aux_sym_6589
  have h1 := MvPolynomial.vars_mul _ _ aux_sym_6589
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem mvpoly_complex_le_lem_8 {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

theorem complex_analytic_of_linear_map_lem_9 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem complex_analytic_lem_76 {aux_sym_4937 ℓ : ℕ} (j : Fin aux_sym_4937) {u : ℂ → X aux_sym_4937 ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := complex_analytic_of_linear_map_lem_9 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin aux_sym_4937 → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

section frame

variable {M : AuxNs400} {T : ℕ → ℝ} {S : AuxNs274 M.K 0} {g : AuxNs2351 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {aux_sym_2504 : AuxNs223 M}

theorem aux_iff_lem_1444 {S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ} {m : ℕ} {x : X M.K 0} :
    x ∈ aux_sym_2504.pull S S' m ↔ x ∈ S m ∧ aux_sym_2504.emb m x ∈ S' m := by
  unfold AuxNs223.pull
  exact Finset.mem_filter

theorem aux_iff_lem_1061 {m : ℕ} {y : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ} : y ∈ aux_sym_2504.aux_sym_8053 S m ↔ ∃ x ∈ S m, aux_sym_2504.emb m x = y := by
  unfold AuxNs223.aux_sym_8053
  exact Finset.mem_image

theorem card_eq_lem_57 (hF : aux_sym_2504.Spec T S g Λ Pm) (m : ℕ) : (aux_sym_2504.aux_sym_8053 S m).card = (S m).card := by
  classical
  unfold AuxNs223.aux_sym_8053
  convert Finset.card_image_of_injOn (hF.inj m)

theorem card_le_lem_290 {S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ} (hS' : AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S)) (m : ℕ) :
    (S' m).card ≤ (aux_sym_2504.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((aux_sym_2504.pull S S' m).image (aux_sym_2504.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := aux_iff_lem_1061.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (aux_iff_lem_1444.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem complex_eq_lem_480 (hF : aux_sym_2504.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    aux_sym_6010 (g m x) e = (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (aux_sym_2504.emb m x).1 (aux_sym_2504.eg e) := by
  rw [← hF.fld_887 m x hx]
  exact hF.fld_787 m _ e

theorem complex_sum_eq_lem_59 (hF : aux_sym_2504.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin aux_sym_2504.ℓ) :
    (aux_sym_2504.emb m x).2 i = ∑ j, ((aux_sym_2504.aux_sym_3340 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.aux_sym_7816 m (aux_sym_2504.emb m x), hF.fld_2360 m x hx]

theorem eventually_sum_iff_lem_2 {n : ℕ} {T : ℕ → ℝ} {S : AuxNs274 n 0} {μ : Fin n → ℚ} :
    μ ∈ aux_sym_2662.GL.Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem aux_lem_6646 : aux_sym_2662.AuxNs667.mvpolySubmoduleComplexDef_7 := by
  intro M T S g Λ Pm aux_sym_2504 hT hF
  refine ⟨fun hB => ?_, fun k h_step_42819 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (aux_iff_lem_1444.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_eq_lem_57 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := aux_iff_lem_1061.mp hy
    intro i
    refine ⟨g m x (h_step_42819 i) - aux_sym_2504.aux_sym_6713 m (h_step_42819 i), ?_⟩
    have h1 := complex_eq_lem_480 hF hx (h_step_42819 i)
    have h2 : aux_sym_6010 (g m x) (h_step_42819 i) = ((g m x (h_step_42819 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_lem_290 hS' m

theorem aux_lem_32015 : aux_sym_2662.AuxNs667.mvpolySubmoduleComplexDef_4 := by
  intro M T S g Λ Pm aux_sym_2504 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • aux_sym_2504.aux_sym_3340 i, hF.sum_fld_8 κ hκ, ?_⟩
  rw [eventually_sum_iff_lem_2]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, h_step_2869⟩ := aux_iff_lem_1444.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (aux_sym_2504.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • aux_sym_2504.aux_sym_3340 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [complex_sum_eq_lem_59 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ h_step_2869
  rw [e1, complex_sum_eq_lem_77] at h3
  exact h3.trans (log_le_lem_125 (hT.2 m) hη)

theorem aux_lem_24972 : aux_sym_2662.AuxNs667.schemeMvpolySubmoduleDef := by
  intro M T S g Λ Pm aux_sym_2504 hT hF aux_sym_2961 hl S' hS' h_step_49593
  set i0 : Fin aux_sym_2504.ℓ := ⟨0, hl⟩ with aux_sym_8999
  have aux_sym_8036 : (Pi.single i0 (1 : ℚ) : Fin aux_sym_2504.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin aux_sym_2504.ℓ → ℚ) i • aux_sym_2504.aux_sym_3340 i) = aux_sym_2504.aux_sym_3340 i0 := by
    simp [Pi.single_apply]
  have aux_sym_6589 := hF.sum_fld_8 _ aux_sym_8036
  rw [hs] at aux_sym_6589
  refine ⟨aux_sym_2504.aux_sym_3340 i0, aux_sym_6589, ?_⟩
  obtain ⟨C0, aux_sym_9176⟩ := hF.h_bound aux_sym_2961
  rw [eventually_sum_iff_lem_2]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [aux_sym_9176, hF.eventually_fld_2, h_step_49593 C0] with m hb hc aux_sym_446
  obtain ⟨t0, aux_sym_9449⟩ := aux_sym_446
  rcases (S' m).eq_empty_or_nonempty with he | ⟨h_step_18874, h_step_54125⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [aux_iff_lem_1444, he] at hx
  refine ⟨(h_step_18874.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := aux_iff_lem_1444.mp hx
  have e0 : ∑ j, ((aux_sym_2504.aux_sym_3340 i0 j : ℚ) : ℝ) * (x.1 j).im = ((aux_sym_2504.emb m x).2 i0).im := by
    rw [complex_sum_eq_lem_59 hF hxS, complex_sum_eq_lem_77]
  rw [e0]
  have hh : aux_sym_2504.h m (aux_sym_2504.emb m x) = aux_sym_2504.h m h_step_18874 := hc _ (hS' m hy) _ (hS' m h_step_54125)
  have hb' := hb (aux_sym_2504.emb m x) h_step_18874
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have aux_sym_799 := aux_sym_9449 _ hy
  have aux_sym_4050 := aux_sym_9449 _ h_step_54125
  have aux_sym_9572 : 1 ≤ T m := hT.2 m
  have h_step_41466 : 0 < T m := by linarith
  have hd : ‖(aux_sym_2504.emb m x).1 - h_step_18874.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(aux_sym_2504.emb m x).1 - h_step_18874.1‖ = ‖((aux_sym_2504.emb m x).1 - t0) - (h_step_18874.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(aux_sym_2504.emb m x).1 - t0‖ + ‖h_step_18874.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have aux_sym_8200 : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add h_step_41466, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(aux_sym_2504.emb m x).2 - h_step_18874.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos h_step_41466 C0).le).trans aux_sym_8200.le)
  have hi : |((aux_sym_2504.emb m x).2 i0).im - (h_step_18874.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((aux_sym_2504.emb m x).2 - h_step_18874.2) i0).trans hE)
  have h1 := Real.one_le_rpow aux_sym_9572 hη.le
  linarith

theorem aux_lem_3267 : aux_sym_2662.AuxNs667.aux_sym_9010 := by
  intro M T S g Λ Pm aux_sym_2504 hT hF k h_step_42819 aux_sym_5952 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_step_41509, h_step_43943, h_step_7652⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_step_42819 i) - MvPolynomial.C ((aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_step_42819 i) - ((aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h_step_41509
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_step_42819
      (fun i => ((aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [mvpoly_eval_of_complex_lem_10, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, aux_sym_5952.extend_apply, hcan]
  · intro v aux_sym_6589
    have h1 := MvPolynomial.vars_bind₁ σ G aux_sym_6589
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := mvpoly_complex_subset_lem_2 (h_step_42819 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (mvpoly_le_of_complex_lem σ (fun i => mvpoly_complex_le_lem_8 _ _ _) G).trans h_step_43943
  · intro x hx
    obtain ⟨hxS, h_step_2869⟩ := aux_iff_lem_1444.mp hx
    rw [mvpoly_eval_of_complex_lem_10, ← h_step_7652 _ h_step_2869]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, complex_eq_lem_480 hF hxS, hcan]

theorem aux_lem_8663 : aux_sym_2662.AuxNs667.aux_sym_2249 := by
  intro M T S g Λ Pm aux_sym_2504 hF
  obtain ⟨C, hz⟩ := hF.linear_map_complex_fld
  filter_upwards [hF.encode, hz] with m h_step_14687 h_step_9658
  obtain ⟨h_step_3633, aux_sym_1056, hζ, -⟩ := h_step_9658
  intro x hx y hy hy0 aux_sym_398 hnc hH
  have hx' : aux_sym_2504.emb m x ∈ aux_sym_2504.aux_sym_8053 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (aux_sym_2504.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨fun s => aux_sym_2504.aux_sym_3966 m (y s), fun s => aux_sym_2504.zeta m (y s), ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => aux_sym_2504.aux_sym_3966 m (y s) e) = fun s =>
        (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (aux_sym_2504.eg e) :=
      funext fun s => hF.fld_787 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (complex_analytic_lem_76 _ hy))
  · have e1 : (fun s => aux_sym_2504.zeta m (y s)) = fun s => h_step_3633 + aux_sym_1056 (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (complex_analytic_of_linear_map_lem_9 aux_sym_1056 hy)
  · show aux_sym_2504.zeta m (y 0) = x.1
    rw [hy0, hF.fld_2360 m x hx]
  · filter_upwards [ht.eventually (h_step_14687 _ hx'), aux_sym_398] with s h1 h2
    exact h1 h2.1 h2.2

end

end aux_sym_2662.AuxNs667.SchemeMvpolyNs2
