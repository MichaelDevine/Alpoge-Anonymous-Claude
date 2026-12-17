import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs15
open _root_.aux_sym_5167.aux_sym_7962.Order AuxNs102 Complex

variable {k d : ℕ}

private theorem complex_continuous_eq_lem_2 (aux_sym_10737 : aux_decl_857) (hk : 0 < k) (u₀ : AuxNs1909 k d)
    (z : ℂ × ℂ) (hsep : (u₀.F z.1).Separable) (aux_sym_5102 : (u₀.F z.1).IsRoot z.2) :
    ∃ (g : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ z.1 ∈ V ∧ ContinuousOn g V ∧ g z.1 = z.2 ∧
      ∀ T ∈ V, (u₀.F T).IsRoot (g T) := by
  obtain ⟨hcov, -⟩ := aux_sym_10737 k d hk
  let p : {z : (AuxNs1909 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u₀, z.1), z.2), aux_sym_5102⟩
  obtain ⟨e, hpe, hfe⟩ := hcov.isLocalHomeomorphOn p (by exact hsep)
  have hep : e p = (u₀, z.1) := (congrFun hfe p).symm
  have h_step_23906 : ∀ q ∈ e.target, (e.symm q).1.1 = q := fun q hq =>
    (congrFun hfe (e.symm q)).trans (e.right_inv hq)
  have aux_sym_1068 : Continuous fun T : ℂ => (u₀, T) := continuous_const.prodMk continuous_id
  refine ⟨fun T => (e.symm (u₀, T)).1.2, (fun T => (u₀, T)) ⁻¹' e.target,
    e.open_target.preimage aux_sym_1068, ?_, ?_, ?_, ?_⟩
  · show (u₀, z.1) ∈ e.target
    rw [← hep]
    exact e.map_source hpe
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn
      (e.continuousOn_symm.comp aux_sym_1068.continuousOn fun T hT => hT)
  · show (e.symm (u₀, z.1)).1.2 = z.2
    rw [← hep, e.left_inv hpe]
  · intro T hT
    have aux_sym_1515 := (e.symm (u₀, T)).2
    rw [h_step_23906 _ hT] at aux_sym_1515
    exact aux_sym_1515

theorem eventually_nhds_le_of_complex_lem (aux_sym_10737 : aux_decl_857) (aux_sym_7158 : complexEventuallyNhdsDef)
    (S : Frame k d) (u₀ : AuxNs1909 k d) (A A' : ℝ) (B : ℂ) (b₀ : ℂ × ℂ → Fin k → ℂ) (hk : 0 < k)
    (hB : B.re ∈ Ioo A A') (hreg : ∀ T : ℂ, T.re ∈ Icc A A' → T ≠ B → (u₀.F T).Separable)
    (hb₀ : ∀ z ∈ u₀.aux_sym_5632 univ, ContinuousAt b₀ z) (h' : ℝ) (hh' : B.im < h') (c ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ x y : ℝ, x ∈ Ioo A A' → x ≠ B.re → (⟨x, y⟩ : ℂ) ∈ ball B ρ → ∀ j j',
      ¬(S.M u₀ A A' h').SameCycle j j' →
        c ≤ ‖b₀ (⟨x, y⟩, S.Y j' (u₀, x, y)) - b₀ (⟨x, y⟩, S.Y j (u₀, x, y))‖) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ u₀.aux_sym_5632 (ball B r \ {B}), ∀ z' ∈ u₀.aux_sym_5632 (ball B r \ {B}),
      z'.1 = z.1 → z' ∉ connectedComponentIn (u₀.aux_sym_5632 (ball B r \ {B})) z → c ≤ ‖b₀ z' - b₀ z‖ := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 (S.low u₀)
  set h := min N (B.im - 1) with h_step_20419
  have h_step_37174 : h < B.im := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h_step_26426 : ∀ x ∈ Icc A A', x ≠ B.re → ∀ y, aux_sym_8954 u₀ x y := fun x hx hxB y =>
    hreg ⟨x, y⟩ hx fun hxy => hxB (by rw [← hxy])
  have hA : A ∈ Icc A A' := ⟨le_rfl, hB.1.le.trans hB.2.le⟩
  have hA' : A' ∈ Icc A A' := ⟨hB.1.le.trans hB.2.le, le_rfl⟩
  have hadm : aux_sym_7570 u₀ A A' h := ⟨hA.2, fun y => ⟨h_step_26426 A hA hB.1.ne y, h_step_26426 A' hA' hB.2.ne' y⟩,
    fun x hx => hreg ⟨x, h⟩ hx fun hxB => by
      have := congrArg Complex.im hxB
      simp only at this
      linarith⟩
  have hM : S.M u₀ A A' h = 1 := hN h (min_le_left _ _) A A' hadm
  obtain ⟨-, aux_sym_3753⟩ := aux_sym_7158 k d S u₀ A A' h h' B hk hB ⟨h_step_37174, hh'⟩ fun x hx y hxy =>
    hreg ⟨x, y⟩ hx fun hxB => by
      subst hxB
      rcases hxy with hxy | hxy
      · exact hxy rfl
      · exact hxy.2 rfl
  have hr₀ : 0 < min ρ (min (B.re - A) (A' - B.re)) :=
    lt_min hρ (lt_min (by linarith [hB.1]) (by linarith [hB.2]))
  filter_upwards [aux_sym_3753, Ioo_mem_nhdsGT hr₀] with r hr hrs
  have h_step_37628 : r ≤ ρ := hrs.2.le.trans (min_le_left _ _)
  have hball : ∀ T ∈ ball B r, T.re ∈ Ioo A A' := by
    intro T hT
    have hle : |T.re - B.re| < r := by
      have := Complex.abs_re_le_norm (T - B)
      rw [mem_ball, dist_eq_norm] at hT
      simp only [Complex.sub_re] at this
      linarith
    have h1 : r ≤ B.re - A := hrs.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : r ≤ A' - B.re := hrs.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at hle
    constructor <;> linarith
  have key : ∀ (x y : ℝ) (Y Y' : ℂ), x ≠ B.re → ((⟨x, y⟩ : ℂ), Y) ∈ u₀.aux_sym_5632 (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∈ u₀.aux_sym_5632 (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∉ connectedComponentIn (u₀.aux_sym_5632 (ball B r \ {B})) ((⟨x, y⟩ : ℂ), Y) →
      c ≤ ‖b₀ ((⟨x, y⟩ : ℂ), Y') - b₀ ((⟨x, y⟩ : ℂ), Y)‖ := by
    intro x y Y Y' hx hY hY' hnot
    have hxs : x ∈ Ioo A A' := hball _ hY.1.1
    obtain ⟨hbij, -, -⟩ := S.line u₀ x y (h_step_26426 x (Ioo_subset_Icc_self hxs) hx)
    have hroots : ∀ Z, ((⟨x, y⟩ : ℂ), Z) ∈ u₀.aux_sym_5632 (ball B r \ {B}) →
        Z ∈ (u₀.F ⟨x, y⟩).rootSet ℂ := fun Z aux_sym_5944 =>
      (Polynomial.mem_rootSet_of_ne aux_sym_5944.2.1.ne_zero).2 (by simpa using aux_sym_5944.2.2)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (hroots Y hY)
    obtain ⟨j', -, hj'⟩ := hbij.surjOn (hroots Y' hY')
    subst hj hj'
    by_cases hc : (S.M u₀ A A' h').SameCycle j j'
    · refine absurd (hr x y j j' hY.1.1 hx ?_) hnot
      rw [hM, inv_one, one_mul, mul_one, ite_self]
      exact hc
    · exact hsep x y hxs hx (ball_subset_ball h_step_37628 hY.1.1) j j' hc
  rintro ⟨⟨x, y⟩, Y⟩ hz ⟨T', Y'⟩ hz' heq hnot
  simp only at heq
  subst heq
  by_cases aux_sym_8919 : x ≠ B.re
  · exact key x y Y Y' aux_sym_8919 hz hz' hnot
  rw [not_ne_iff] at aux_sym_8919
  set T : ℂ := ⟨x, y⟩ with hT
  obtain ⟨g, V, hVo, h_step_24441, aux_sym_8786, h_step_3337, hgr⟩ :=
    complex_continuous_eq_lem_2 aux_sym_10737 hk u₀ (T, Y) hz.2.1 hz.2.2
  obtain ⟨g', V', h_step_15986, h_step_9648, h_step_11110, h_step_24229, h_step_45568⟩ :=
    complex_continuous_eq_lem_2 aux_sym_10737 hk u₀ (T, Y') hz'.2.1 hz'.2.2
  have hUo : IsOpen (ball B r \ {B}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.1 ((hVo.inter h_step_15986).inter hUo) T ⟨⟨h_step_24441, h_step_9648⟩, hz.1⟩
  have h_step_2856 : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), ball T ε₀ ⊆ W → ContinuousOn f W → f T = Z →
      (∀ S ∈ W, (u₀.F S).IsRoot (f S)) → ∀ S ∈ ball T ε₀,
        (S, f S) ∈ connectedComponentIn (u₀.aux_sym_5632 (ball B r \ {B})) (T, Z) := by
    intro f W Z hW hf h_step_48527 hfr S hS
    have hpre : IsPreconnected ((fun S => (S, f S)) '' ball T ε₀) :=
      (convex_ball T ε₀).isPreconnected.image _ ((continuousOn_id.prodMk hf).mono hW)
    refine hpre.subset_connectedComponentIn ⟨T, mem_ball_self hε₀, by simp [h_step_48527]⟩ ?_ ⟨S, hS, rfl⟩
    rintro _ ⟨S', hS', rfl⟩
    have hSU := (hsub hS').2
    exact ⟨hSU, hreg S' (Ioo_subset_Icc_self (hball S' hSU.1)) hSU.2, hfr S' (hW hS')⟩
  have hbound : ∀ ε ∈ Ioo (0 : ℝ) ε₀, c ≤ ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖ := by
    intro ε hε
    have hmem : T + (ε : ℂ) ∈ ball T ε₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε.1]
      exact hε.2
    have h1 := h_step_2856 g V Y (fun S hS => (hsub hS).1.1) aux_sym_8786 h_step_3337 hgr _ hmem
    have h2 := h_step_2856 g' V' Y' (fun S hS => (hsub hS).1.2) h_step_11110 h_step_24229 h_step_45568 _ hmem
    have h_step_39840 : T + (ε : ℂ) = ⟨x + ε, y⟩ := by apply Complex.ext <;> simp [hT]
    rw [h_step_39840] at h1 h2 ⊢
    refine key (x + ε) y _ _ (by rw [aux_sym_8919]; linarith [hε.1]) (connectedComponentIn_subset _ _ h1)
      (connectedComponentIn_subset _ _ h2) fun aux_sym_7472 => hnot ?_
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq aux_sym_7472, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn hz'
  have aux_sym_8385 : Tendsto (fun ε : ℝ => T + (ε : ℂ)) (𝓝 0) (𝓝 T) := by
    have : Continuous fun ε : ℝ => T + (ε : ℂ) := continuous_const.add Complex.continuous_ofReal
    simpa using this.tendsto 0
  have aux_sym_2202 : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), IsOpen W → T ∈ W → ContinuousOn f W → f T = Z →
      (T, Z) ∈ u₀.aux_sym_5632 univ → Tendsto (fun ε : ℝ => b₀ (T + ε, f (T + ε))) (𝓝 0) (𝓝 (b₀ (T, Z))) := by
    intro f W Z hW h_step_33947 hf h_step_48527 aux_sym_5944
    subst h_step_48527
    have aux_sym_8343 : ContinuousAt (fun S => (S, f S)) T :=
      continuousAt_id.prodMk (hf.continuousAt (hW.mem_nhds h_step_33947))
    have := (hb₀ _ aux_sym_5944).tendsto.comp (aux_sym_8343.tendsto.comp aux_sym_8385)
    simpa [Function.comp_def] using this
  have htend : Tendsto (fun ε : ℝ => ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖) (𝓝[>] 0)
      (𝓝 ‖b₀ (T, Y') - b₀ (T, Y)‖) :=
    (((aux_sym_2202 g' V' Y' h_step_15986 h_step_9648 h_step_11110 h_step_24229 ⟨trivial, hz'.2⟩).sub
      (aux_sym_2202 g V Y hVo h_step_24441 aux_sym_8786 h_step_3337 ⟨trivial, hz.2⟩)).norm).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hbound ε hε)

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs15
