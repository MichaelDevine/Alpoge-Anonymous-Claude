import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open CoreArithmeticNs52

variable {k d : ℕ}

private theorem core_arithmetic_eventually_lem_44 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem core_arithmetic_mem_of_cont_lem_2 {X : Type} [TopologicalSpace X] {Ω : Set X} (h_step_hyp_61992 : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (h_step_hyp_61992.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem core_arithmetic_eq_lem_5462 {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra coeff_ne_zero_of_val_lem
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem core_arithmetic_exists_of_prod_lem {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at witt_subspace_prop_of_mvpoly_poly_lem_138
  obtain ⟨i, -, hi⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private theorem cont_prop_lem_74 {u : ℂ → Plane k d} {r : ℝ} {x : ℝ → CoreArithmeticNs3170 k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem core_arithmetic_prop_lem_1960 {u : ℂ → Plane k d} {r : ℝ} {x : ℝ → CoreArithmeticNs3170 k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem core_arithmetic_prop_lem_3544 (core_arithmetic_eq_lem_6780 : CoreArithmeticStruct504) (val_fld_3700 : ContStruct8) (core_arithmetic_eq_lem_14054 : IsSeparableProdEventuallyPred)
    (nested : IsInjMonoProdEventuallyPred) (val_fld_586 : ContStruct6) (val_fld_5382 : IsCardAbsIffPred2) (Q : ArtinGaloisNs206 k (d + 2))
    (A : TowerConstants (CoreArithmeticNs3170 k (d + 2))) (Ω : Set (CoreArithmeticNs3170 k (d + 2))) (v : Fin k) (hQ : Q.CoreArithmeticClosureNs A Ω v)
    (u : ℂ → Plane k (d + 2)) (hu : AnalyticAt ℂ u 0) (hn : ¬(u 0).PolynomialRingsNs74)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).CoreArithmeticNs3170) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_eq_hyp_4572 : ConvexMeasureNs98 (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → CoreArithmeticNs3170 k (d + 2), x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬IsContExistsPred A x 1 := by
  classical
  obtain ⟨N, y, hN, hy, mvpoly_poly_tot_deg_le_lem_206⟩ := core_arithmetic_eq_lem_14054 (d + 2) (fun s => (u s).2) (analyticAt_snd.comp hu)
    (hg.mono fun s hs => hs.2)
  have h_prod_ne_zero_hyp : coeff_le_lem_2 (u 0).2 = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using mvpoly_poly_tot_deg_le_lem_206.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => h_eq_hyp_4572.2.2 (y 0 i) (Or.inr (by
    rw [h_prod_ne_zero_hyp, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)))
  choose τ h_mem_hyp_3380 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    core_arithmetic_eq_lem_5462 h_eq_hyp_4572.1 (h_eq_hyp_4572.2.1 t ht) (h ▸ h_eq_hyp_4572.2.1 t' ht')
  have deriv_coeff_nat_deg_le_lem_6 : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [deriv_coeff_nat_deg_le_lem_6.eventually hg, nhdsWithin_le_nhds mvpoly_poly_tot_deg_le_lem_206] with s hs hps
    have h := hs.2
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (h_mem_hyp_3380 i) _ (h_mem_hyp_3380 j) h]
  obtain ⟨ω, hω⟩ := nested (d + 2) Q.R y hy hinj core_arithmetic_eq_of_has_deriv_lem_2
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact h_eq_hyp_4572.2.1 _ (h_mem_hyp_3380 i)))
  obtain ⟨h_ne_zero_hyp_538, O, hO, h_ne_zero_hyp_726⟩ := val_fld_5382 k d Q (u 0) L a β h_eq_hyp_4572
  have h_step_hyp_47996 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O ∧ ContinuousAt u s :=
    (hu.continuousAt.eventually_mem hO).and (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [witt_subspace_prop_of_mvpoly_poly_lem_138.eventually (hω.and (core_arithmetic_eventually_lem_44 (mvpoly_poly_tot_deg_le_lem_206.and hcol))),
    core_arithmetic_eventually_lem_44 h_step_hyp_47996, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx h_eq_hyp_1346
  obtain ⟨h_step_hyp_57374, h_step_hyp_41202⟩ := hρ
  have h_le_hyp_12874 : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := cont_prop_lem_74 hx fun θ => (hr θ).2
  have hxp := core_arithmetic_prop_lem_1960 hx
  have h_step_hyp_11138 : IsContExistsPred A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((val_fld_586 _ A 1).1 x hxc).2 hxp h_eq_hyp_1346 (N * ω) (N * k.factorial)
  have h_cont_hyp_194 : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have h_eq_hyp_5516 := core_arithmetic_mem_of_cont_lem_2 hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have h_cont_hyp_64 : Continuous fun θ => (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).poly_deriv_ne_zero_lem :=
    continuous_induced_rng.2 ((continuous_snd.comp continuous_subtype_val).comp h_cont_hyp_194)
  obtain ⟨φ, hφ, -⟩ := ((val_fld_3700 _ _ Q.R.K Q.R.cocycle).1 _ h_cont_hyp_64).1
  have hfix := ((hQ.2 _ φ 1 h_cont_hyp_194 h_eq_hyp_5516 hφ h_step_hyp_11138).1).1 rfl
  have h_step_hyp_36192 : ∀ θ : ℝ, coeff_le_lem_2 (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).poly_deriv_ne_zero_lem.1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (h_step_hyp_41202 (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, h_le_hyp_12874] at h
    change coeff_le_lem_2 (x _).1.2 = _
    rw [hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, h_step_hyp_57022, hl, h_step_hyp_10114⟩ := h_step_hyp_57374 k.factorial _ φ h_step_hyp_36192 hφ
  have hclosed := core_arithmetic_eq_lem_6780.twist d (Fin k) _ k.factorial col ψ l (Q.edges _).1.1 (Nat.factorial_pos k)
    (by simp) hmono h_step_hyp_57022 hl (hφψ ▸ hfix)
  obtain ⟨matrixDef_356, h_step_hyp_34518, h_card_hyp_132⟩ := h_ne_zero_hyp_726 (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)) (by rw [hx]; exact (hr _).1)
  have h_eq_hyp_322 : ∀ p, ∃ i, Q.R.y (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).poly_deriv_ne_zero_lem p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ matrixDef_356 p = τ i := fun p => by
    obtain ⟨i, hi⟩ := core_arithmetic_exists_of_prod_lem ((Q.R.prod _).symm.trans (h_step_hyp_36192 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, core_arithmetic_eq_lem_5462 h_eq_hyp_4572.1 ((h_step_hyp_34518.2 p).2) ?_⟩
    rw [hi]
    exact (h_step_hyp_41202 ω).2 i
  have h_step_hyp_50286 : ∀ p q, col p = col q ↔ matrixDef_356 p = matrixDef_356 q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := h_eq_hyp_322 p
    obtain ⟨j, hj, h_ne_zero_hyp_424⟩ := h_eq_hyp_322 q
    rw [h_step_hyp_10114 p q i j hi hj, hpi, h_ne_zero_hyp_424, hτ i, hτ j]
    exact ⟨fun h => hβ _ (h_mem_hyp_3380 i) _ (h_mem_hyp_3380 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have hnormal : ∀ t < L, (u 0).IsWittSubspaceNeZeroPred14 (β t) := fun t ht => by
    refine (h_card_hyp_132 t ht).2.2.2 fun w => ?_
    by_cases hp : ∃ p, matrixDef_356 p = t
    · obtain ⟨p, rfl⟩ := hp
      have h_step_hyp_9594 : (Finset.univ.filter fun i => matrixDef_356 i = matrixDef_356 p) = core_arithmetic_prop_of_matrix_lem col p := by
        ext j
        simp [core_arithmetic_prop_of_matrix_lem, h_step_hyp_50286]
      rw [h_step_hyp_9594]
      exact hclosed p w
    · push Not at hp
      have hempty : (Finset.univ.filter fun i => matrixDef_356 i = t) = ∅ := by
        ext j
        simp [hp j]
      rw [hempty]
      refine ⟨1, one_pos, ?_⟩
      have h1 : Arithmetic2.MilnorWood.Order.coreArithmeticDef_36 (∅ : Finset (Fin (d + 2))) = 1 := by
        simp [Arithmetic2.MilnorWood.Order.coreArithmeticDef_36, Arithmetic2.MilnorWood.Order.abs_sum_exists_of_deg_lem]
      rw [h1, one_pow]
      exact (core_arithmetic_eq_lem_6780.sum_eq_lem_1714 d (Fin k) _ w).2.2.1
  apply hn
  intro T
  by_cases hT : ∃ t < L, T = β t
  · obtain ⟨t, ht, rfl⟩ := hT
    exact hnormal t ht
  · push Not at hT
    exact h_ne_zero_hyp_538 T hT

theorem core_arithmetic_eq_lem_17536 : IsCoreArithmeticEqPred1260 := by
  intro core_arithmetic_eq_lem_6780 val_fld_3700 core_arithmetic_eq_lem_14054 nested val_fld_3660 val_fld_586 zmodDef_138 val_fld_5382 k d Q A Ω v hQ u hu hn hg
  obtain ⟨η, L, a, β, h_eq_hyp_4572⟩ := zmodDef_138 k (d + 2) (u 0) Q.pos
  have hS := val_fld_3660 k (d + 2)
  have h_step_hyp_58940 : ∀ (κ : ℂ) (w : Plane k (d + 2)), κ ≠ 0 → ((Plane.tensorLiouvilleDef_6 κ w).CoreArithmeticNs3170 ↔ w.CoreArithmeticNs3170) := fun κ w hκ =>
    ((hS.2 w κ).2.2.2.1 hκ).2.2
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h_step_hyp_18170 : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => Plane.tensorLiouvilleDef_6 (Complex.exp (η * Complex.I)) (u s)) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × Plane k (d + 2) => Plane.tensorLiouvilleDef_6 w.1 w.2)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) h_step_hyp_18170
  have hn' : ¬(Plane.tensorLiouvilleDef_6 (Complex.exp (η * Complex.I)) (u 0)).PolynomialRingsNs74 := fun h =>
    hn ((((hS.2 (u 0) _).2.2.2.1 hκ).2.1).1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (Plane.tensorLiouvilleDef_6 (Complex.exp (η * Complex.I)) (u s)).CoreArithmeticNs3170 :=
    hg.mono fun s hs => (h_step_hyp_58940 _ _ hκ).2 hs
  have hA := core_arithmetic_prop_lem_3544 core_arithmetic_eq_lem_6780 val_fld_3700 core_arithmetic_eq_lem_14054 nested val_fld_586 val_fld_5382 Q A Ω v hQ _ hu' hn' hg'
    h_eq_hyp_4572
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, core_arithmetic_eventually_lem_44 hE] with r hr hc x g hx0 hx h_eq_hyp_1346 hg1
  subst hg1
  have hxc := cont_prop_lem_74 hx hc
  let H : ℝ × ℝ → CoreArithmeticNs3170 k (d + 2) := fun p =>
    ⟨Plane.tensorLiouvilleDef_6 (Complex.exp ((p.2 * η : ℝ) * Complex.I)) (x p.1).1,
      (h_step_hyp_58940 _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have h_ne_zero_hyp_124 : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × Plane k (d + 2) => Plane.tensorLiouvilleDef_6 w.1 w.2) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have h_step_hyp_3160 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := core_arithmetic_prop_lem_1960 hx 0
    rw [zero_add] at h
    simp only [H, h]
  have h_ne_zero_hyp_280 : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have h_eq_hyp_7022 := (val_fld_586 _ A 1).2 H h_ne_zero_hyp_124 h_step_hyp_3160 (h_ne_zero_hyp_280 ▸ h_eq_hyp_1346)
  have h_log_height_le_hyp_4 : H (0, 1) ∈ Ω := core_arithmetic_mem_of_cont_lem_2 hQ.1 (f := fun t => H (0, t))
    (h_ne_zero_hyp_124.comp (by fun_prop)) (a := 0) (by simpa only [h_ne_zero_hyp_280] using congrFun h_ne_zero_hyp_280 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) h_log_height_le_hyp_4 (fun θ => by simp [H, hx]) h_eq_hyp_7022

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
