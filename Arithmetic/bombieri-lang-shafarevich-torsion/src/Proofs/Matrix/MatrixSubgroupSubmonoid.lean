import Proofs.MvPolynomial.MvpolyPolyMatrixEq26
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 aux_sym_7103 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809 aux_sym_10930)
open aux_sym_9078.aux_sym_3096 (IC aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)
variable {g M m n : ℕ}

theorem aux_lem_22573 (aux_sym_1247 : AuxNs459) (aux_sym_2765 : aux_sym_9774) {𝒯 : Finset (Finset (aux_sym_6119 g M))} (lv : AuxNs5727 g M 𝒯) {T : Finset (aux_sym_6119 g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : aux_sym_6119 g M} {β : ℂ → complexDef_360 g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ aux_sym_5808 g ∧ aux_sym_9136 M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖aux_sym_177 M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, aux_sym_177 M c₀ (sym (β (t * I))) c = 1) :
    AuxNs3567 β := by
  obtain ⟨c, C, -, H⟩ := aux_sym_2765 g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖aux_sym_9136 M τ‖ ≤ B * ‖aux_sym_9136 M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [aux_sym_177, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖aux_sym_9136 M τ c₀‖ ^ 4 ^ g ≤ B * ‖aux_sym_4076 M T τ‖ := by
      simp only [aux_sym_177, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [aux_sym_10930, auxDef_2809, aux_eq_lem_13595 (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ h1).1.1]; exact e i j
theorem ne_zero_of_complex_tendsto_lem (aux_sym_1543 : auxDef_3082) {𝒯 : Finset (Finset (aux_sym_6119 g M))} {c' : ℝ} (AuxStruct50 : Base g M c' 𝒯) {c₀ : aux_sym_6119 g M}
    {β : ℂ → complexDef_360 g} {b : complexDef_360 g} (hb : AuxNs6770 β b) {x : ℝ → aux_sym_6119 g M → ℂ} {a : aux_sym_6119 g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, aux_sym_9136 M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = aux_sym_177 M c₀ (sym (β (t * I))) c) :
    aux_sym_9136 M (sym b) c₀ ≠ 0 ∧ ∀ c, aux_sym_9136 M (sym b) c = aux_sym_9136 M (sym b) c₀ * a c := by
  have h1 : ∀ c, aux_sym_9136 M (sym b) c = aux_sym_9136 M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_nhds_of_complex_lem_23 aux_sym_1543 hb _) ((tendsto_nhds_of_complex_lem_23 aux_sym_1543 hb _).mul (hx c)) (h.mono fun t ht => by
      change aux_sym_9136 M _ c = aux_sym_9136 M _ c₀ * x t c
      rw [ht.2, aux_sym_177, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := AuxStruct50.aux_sym_4076 _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [AuxStruct50.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem aux_lem_27398 (aux_sym_1247 : AuxNs459) {𝒯 : Finset (Finset (aux_sym_6119 g M))} {c' : ℝ} (AuxStruct50 : Base g M c' 𝒯) {τ τ' : aux_sym_3628 g}
    (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) (e : aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M τ')) :
    ∃ κ ∈ aux_sym_472 g M, AuxNs1940 (2 * M) κ.1 1 ∧ τ' = aux_sym_47 κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := AuxStruct50.sep _ h _ h' e
  rcases AuxStruct50.aux_sym_6874 γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : aux_sym_5458 g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : aux_sym_345 ε.1 = -1 := by ext i j; simp [ε, aux_sym_345, one_apply]
  have a : ∀ x, complexDef_601 (aux_sym_345 ε.1) x = x := fun x => by rw [q]; exact ((aux_sym_1247 g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(aux_sym_1247 g).1, a, one_smul]⟩),
    AuxNs6879.aux_iff_lem_1224.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, AuxNs6879.aux_iff_lem_1224.1 c, ← map_mul]; simp [ε]
  · rw [e, (aux_sym_1247 g).1, (aux_sym_1247 g).1, Submonoid.coe_mul, AuxNs6879.aux_sym_2869,
      (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 ε).1).2 τ h).2.2 _ ((aux_sym_1247 g).2.1 γ).1, a]

theorem aux_decl_25 (aux_sym_1247 : AuxNs459) (H : auxDef_11178) (aux_sym_1543 : auxDef_3082) (aux_sym_2765 : aux_sym_9774) (pu : complexDef_549) (aux_sym_1028 : auxDef_9132) : AuxNs5132 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β aux_sym_5201 R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => aux_mem_lem_694 D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => tendsto_nhds_exists_lem_4 pu ((aux_sym_1028 g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.aux_sym_1028 i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_nhds_lem_211 hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, aux_sym_6738 I c₀ (aux_decl_162 (β i (x * Complex.I))) (aux_decl_177 (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      Is I X (β i (x * Complex.I)).2 t := (aux_decl_1015.eventually eventually_filter_mem_lem_5).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.aux_sym_8060 _ ((P.aux_sym_1028 i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ of_ring_hom_complex_lem_68 φ hξ D.ty⟩
  obtain ⟨h_step_17156, ⟨𝒯, aux_sym_5190, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, AuxStruct50⟩ := aux_sym_5190
  have r1 : ∀ b, AuxNs6770 (fun u => auxDef_10143 false (β i u).1) b → _ := fun b hb =>
    ne_zero_of_complex_tendsto_lem aux_sym_1543 AuxStruct50 hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have aux_sym_2926 : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.aux_sym_6435 i false (aux_lem_22573 aux_sym_1247 aux_sym_2765 aux_sym_5190 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and aux_sym_2926).mono fun x ⟨⟨⟨p1, _, p2, _, _, aux_sym_838⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (aux_sym_838 c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (aux_sym_838 c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.aux_sym_6435 i true (aux_lem_22573 aux_sym_1247 aux_sym_2765 aux_sym_5190 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and aux_sym_2926).mono fun x ⟨⟨⟨_, p1, _, p2, _, aux_sym_838⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (aux_sym_838 c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (aux_sym_838 c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := ne_zero_of_complex_tendsto_lem aux_sym_1543 AuxStruct50 hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have aux_sym_7858 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_lem_27398 aux_sym_1247 AuxStruct50 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, aux_sym_7858, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, aux_sym_5336, AuxNs6879.aux_sym_2711.aux_sym_339 aux_sym_5555 (Nat.mul_dvd_mul_left 2 h_step_17156), b, e1, hb, ?_⟩
    rwa [auxDef_2809, ← aux_sym_3657, aux_eq_lem_569]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, aux_sym_9003, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := aux_lem_27237 H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := aux_eq_lem_4983 hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := aux_eq_lem_15416 S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases aux_sym_5944 : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c aux_sym_5944)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left aux_sym_5944
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c aux_sym_5944).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff aux_sym_9003.ne'] at this
    rw [aux_eq_lem_15874 hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end aux_sym_9078.aux_sym_6091.R
