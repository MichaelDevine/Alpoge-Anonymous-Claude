import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open AuxNs102 AuxNs5779 Complex
open AuxNs3501 (AuxStruct191)

private theorem eventually_nhds_of_complex_lem_4 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem mem_of_continuous_lem {X : Type} [TopologicalSpace X] {Ω : Set X} (h_step_54887 : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (h_step_54887.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem aux_eq_lem_3633 {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra aux_sym_8036
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem eq_of_complex_prod_lem_2 {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have aux_sym_5102 : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at aux_sym_5102
  obtain ⟨i, -, hi⟩ := aux_sym_5102
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

variable {k d n : ℕ}

private theorem continuous_of_complex_lem_34 {u : ℂ → AuxNs3673 k d n} {r : ℝ} {x : ℝ → AuxNs3805 k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem of_complex_lem_436 {u : ℂ → AuxNs3673 k d n} {r : ℝ} {x : ℝ → AuxNs3805 k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem eventually_nhds_eq_of_complex_lem (aux_sym_3265 : AuxNs6255) (aux_sym_8724 : AuxStruct191) (aux_sym_3071 : complexProdDef_5)
    (aux_sym_5397 : continuousDef_26) (aux_sym_5943 : auxDef_575) (aux_sym_10265 : auxDef_8877) (Q : AuxNs4706 k d n)
    (A : AuxStruct14 (AuxNs3805 k (d + 2) n)) (Ω : Set (AuxNs3805 k (d + 2) n)) (v : Fin k) (hQ : Q.AuxNs1591 A Ω v)
    (u : ℂ → AuxNs3673 k (d + 2) n) (hu : AnalyticAt ℂ u 0) (hgen : (u 0).AuxNs1889) (hn : ¬(u 0).AuxNs285)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).aux_sym_8606) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_step_26491 : auxDef_2632 (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → AuxNs3805 k (d + 2) n, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬continuousDef A x 1 := by
  classical
  have aux_sym_5952 := aux_sym_3071 k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hb : AnalyticAt ℂ (fun s => aux_sym_9001 (d + n + 2) (u s)) 0 := (aux_sym_5952.1 (u 0) (mem_univ _)).comp hu
  obtain ⟨N, y, hN, hy, aux_sym_8200⟩ := aux_sym_3265.aux_sym_6138 (d + n + 2) (fun s => aux_sym_9001 (d + n + 2) (u s)) hb
    (hg.mono fun s hs => (aux_sym_5952.2 (u s)).2.1 hs)
  have h_step_1915 : aux_decl_332 (aux_sym_9001 (d + n + 2) (u 0)) = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using aux_sym_8200.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => by
    have aux_sym_5102 : (aux_decl_332 (aux_sym_9001 (d + n + 2) (u 0))).eval (y 0 i) = 0 := by
      rw [h_step_1915, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [(aux_sym_5952.2 (u 0)).1, eval_mul, mul_eq_zero] at aux_sym_5102
    rcases aux_sym_5102 with h | h
    · exact h_step_26491.1.2.2 (y 0 i) (Or.inr h)
    · rw [eval_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨p, -, hp⟩ := h
      obtain ⟨t, ht, aux_sym_2202⟩ := h_step_26491.2 p
      refine ⟨t, ht, ?_⟩
      rw [← aux_sym_2202]
      simpa [sub_eq_zero] using hp
  choose τ h_step_44041 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    aux_eq_lem_3633 h_step_26491.1.1 (h_step_26491.1.2.1 t ht) (h ▸ h_step_26491.1.2.1 t' ht')
  have aux_sym_5406 : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [aux_sym_5406.eventually hg, nhdsWithin_le_nhds aux_sym_8200] with s hs hps
    have h := (aux_sym_5952.2 (u (s ^ N))).2.1 hs
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have aux_sym_8919 : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (h_step_44041 i) _ (h_step_44041 j) h]
  obtain ⟨ω, hω⟩ := aux_sym_3265.nested (d + n + 2) Q.R' y hy hinj aux_sym_8919
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact h_step_26491.1.2.1 _ (h_step_44041 i)))
  obtain ⟨O, hO, h_step_23429⟩ := aux_sym_5943 k d n Q (u 0) L a β h_step_26491
  obtain ⟨O', h_step_27837, hNN⟩ := aux_sym_10265 k d n Q (u 0) L a β h_step_26491
  have h_step_42453 : ∀ᶠ s in 𝓝 (0 : ℂ), (u s ∈ O ∧ u s ∈ O') ∧ ContinuousAt u s :=
    ((hu.continuousAt.eventually_mem hO).and (hu.continuousAt.eventually_mem h_step_27837)).and
      (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have aux_sym_5102 : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [aux_sym_5102.eventually (hω.and (eventually_nhds_of_complex_lem_4 (aux_sym_8200.and hcol))),
    eventually_nhds_of_complex_lem_4 h_step_42453, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx h_step_7790
  obtain ⟨h_step_50786, h_step_36366⟩ := hρ
  have h_step_46271 : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := continuous_of_complex_lem_34 hx fun θ => (hr θ).2
  have hxp := of_complex_lem_436 hx
  have h_step_9780 : continuousDef A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((aux_sym_3265.aux_sym_1261 _ A 1).1 x hxc).2 hxp h_step_7790 (N * ω) (N * k.factorial)
  have h_step_40619 : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have h_step_31700 := mem_of_continuous_lem hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have h_step_11536 : Continuous fun θ => Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) :=
    (aux_sym_5397 k d n Q).1.comp h_step_40619
  obtain ⟨φ, hφ, -⟩ := ((aux_sym_3265.aux_sym_6177 _ _ Q.R'.K Q.R'.cocycle).1 _ h_step_11536).1
  have hfix := ((hQ.2 _ φ 1 h_step_40619 h_step_31700 hφ h_step_9780).1).1 rfl
  have h_step_31923 : ∀ θ : ℝ, aux_decl_332 (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ))).1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (h_step_36366 (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, h_step_46271] at h
    rw [Q.all_eq, hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, h_step_50472, hl, h_step_8903⟩ := h_step_50786 k.factorial _ φ h_step_31923 hφ
  have hclosed := aux_sym_8724.aux_sym_6254 (d + n) (Fin k) _ k.factorial col ψ l (Nat.factorial_pos k) (by simp) hmono h_step_50472
    hl (hφψ ▸ hfix)
  have h_step_37674 : (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O ∧
      (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O' := by
    rw [hx]
    exact (hr _).1
  obtain ⟨aux_sym_3594, h_step_30434⟩ := (h_step_23429 _ h_step_37674.1).1
  have h_step_2030 : ∀ p, ∃ i, Q.R'.y (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0))) p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ aux_sym_3594 p = τ i := fun p => by
    obtain ⟨i, hi⟩ := eq_of_complex_prod_lem_2 ((Q.R'.prod _).symm.trans (h_step_31923 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, aux_eq_lem_3633 h_step_26491.1.1 ((h_step_30434.2 p).2) ?_⟩
    rw [hi]
    exact (h_step_36366 ω).2 i
  have h_step_44515 : ∀ p q, col p = col q ↔ aux_sym_3594 p = aux_sym_3594 q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := h_step_2030 p
    obtain ⟨j, hj, h_step_12684⟩ := h_step_2030 q
    rw [h_step_8903 p q i j hi hj, hpi, h_step_12684, hτ i, hτ j]
    exact ⟨fun h => hβ _ (h_step_44041 i) _ (h_step_44041 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have h_step_8435 : ∀ p, aux_sym_55 aux_sym_3594 p = aux_sym_55 col p := fun p => by
    ext j
    simp [aux_sym_55, h_step_44515]
  exact hn ((hNN _ h_step_37674.2 aux_sym_3594 h_step_30434).2 hgen fun p w => h_step_8435 p ▸ hclosed p w)

theorem aux_lem_22782 : auxDef_4031 := by
  intro aux_sym_3265 aux_sym_8724 aux_sym_3071 aux_sym_1892 aux_sym_5397 aux_sym_1196 aux_sym_5943 aux_sym_10265 k d n Q A Ω v hQ u hu hgen hn hg
  obtain ⟨η, L, a, β, h_step_26491⟩ := aux_sym_1196 k (d + 2) n (u 0) Q.pos
  have hS := aux_sym_1892 k (d + 2) n
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h_step_52168 : ∀ (κ : ℂ) (w : AuxNs3673 k (d + 2) n), κ ≠ 0 → ((w.aux_sym_226 κ).aux_sym_8606 ↔ w.aux_sym_8606) := fun κ w hκ =>
    ((hS.2 w κ).2.2.1 hκ).2.1
  have h_step_16059 : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => (u s).aux_sym_226 (Complex.exp (η * Complex.I))) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × AuxNs3673 k (d + 2) n => w.2.aux_sym_226 w.1)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) h_step_16059
  have h_step_41060 : ((u 0).aux_sym_226 (Complex.exp (η * Complex.I))).AuxNs1889 := ((hS.2 (u 0) _).2.2.1 hκ).2.2.2 hgen
  have hn' : ¬((u 0).aux_sym_226 (Complex.exp (η * Complex.I))).AuxNs285 := fun h =>
    hn (((hS.2 (u 0) _).2.2.1 hκ).1.1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ((u s).aux_sym_226 (Complex.exp (η * Complex.I))).aux_sym_8606 :=
    hg.mono fun s hs => (h_step_52168 _ _ hκ).2 hs
  have hA := eventually_nhds_eq_of_complex_lem aux_sym_3265 aux_sym_8724 aux_sym_3071 aux_sym_5397 aux_sym_5943 aux_sym_10265 Q A Ω v hQ _ hu' h_step_41060 hn'
    hg' h_step_26491
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, eventually_nhds_of_complex_lem_4 hE] with r hr hc x g hx0 hx h_step_7790 hg1
  subst hg1
  have hxc := continuous_of_complex_lem_34 hx hc
  let H : ℝ × ℝ → AuxNs3805 k (d + 2) n := fun p =>
    ⟨(x p.1).1.aux_sym_226 (Complex.exp ((p.2 * η : ℝ) * Complex.I)), (h_step_52168 _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have h_step_3871 : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × AuxNs3673 k (d + 2) n => w.2.aux_sym_226 w.1) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have h_step_2734 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := of_complex_lem_436 hx 0
    rw [zero_add] at h
    simp only [H, h]
  have h_step_8519 : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have h_step_40276 := (aux_sym_3265.aux_sym_1261 _ A 1).2 H h_step_3871 h_step_2734 (h_step_8519 ▸ h_step_7790)
  have h_step_13186 : H (0, 1) ∈ Ω := mem_of_continuous_lem hQ.1 (f := fun t => H (0, t))
    (h_step_3871.comp (by fun_prop)) (a := 0) (by simpa only [h_step_8519] using congrFun h_step_8519 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) h_step_13186 (fun θ => by simp [H, hx]) h_step_40276

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
