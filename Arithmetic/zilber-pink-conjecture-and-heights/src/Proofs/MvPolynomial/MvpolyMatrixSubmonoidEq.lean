import Proofs.MvPolynomial.MvpolyMatrixRingHomMem4
import Proofs.Matrix.MatrixComplexFilter15
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open aux_sym_9078.aux_sym_6091.R (aux_iff_lem_1464 aux_lem_26034 aux_lem_21917 aux_lem_17835 aux_lem_11374 complex_lem_6 aux_lem_14609 lt_of_tendsto_nhds_lem aux_sym_9398 aux_eq_lem_2796)

theorem aux_eq_lem_1049 {a b : AuxNs196 (g + r) ℤ} (ha : ∀ j, a *ᵥ low ℤ g j = low ℤ g j)
    (hb : ∀ j, b (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) : aux_sym_8626 (a * b) = aux_sym_8626 a * aux_sym_8626 b := by
  have cn : ∀ (i : Fin g) (k : Fin r), Fin.castAdd r i ≠ Fin.natAdd g k := fun i k e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  ext i j
  have h1 : ∀ k, a (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (.inl (Fin.natAdd g k)) = 0 := fun k => by
    have := congrFun (ha k) (Sum.map (Fin.castAdd r) (Fin.castAdd r) i)
    rw [low, mulVec_single_one, Pi.single_eq_of_ne (by rcases i with i | i <;> simp [cn])] at this
    exact this
  have h2 : ∀ k, b (.inr (Fin.natAdd g k)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j) = 0 := fun k => by
    rw [hb, Pi.single_eq_of_ne (by rcases j with j | j <;> simp [cn])]
  simp only [aux_sym_8626, submatrix_apply, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Sum.map_inl, Sum.map_inr]
theorem aux_lem_11129 (hA : auxDef_5434) (lw : Lw g M) {γ : aux_sym_5458 (g + r)} (h : AuxStruct23 M γ) (L : ℕ) : AuxNs51 L γ.1 :=
  (hA g r M lw (fun _ => ⟨0, aux_lt_lem_882 lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
theorem aux_lem_33443 (l : aux_sym_3875) (hA : auxDef_5434) (lw : Lw g M) {γ δ : aux_sym_5458 (g + r)} (h : AuxStruct23 M γ) (h' : AuxStruct23 M δ) : AuxStruct23 M (γ * δ) :=
  ⟨mul_mem h.1 h'.1, AuxNs6879.aux_iff_lem_1224.2 (by
    rw [Submonoid.coe_mul, aux_eq_lem_1049 (aux_sym_9218 l h.1) fun j => ((aux_lem_11129 hA lw h' 1).2.2 j).1, map_mul, AuxNs6879.aux_iff_lem_1224.1 h.2,
      AuxNs6879.aux_iff_lem_1224.1 h'.2, ← map_mul, mul_one])⟩
theorem aux_ne_zero_lem_943 (hA : auxDef_5434) (lw : Lw g M) (c₀ : aux_sym_6119 g M) {γ : aux_sym_5458 (g + r)} (h : AuxStruct23 M γ) {L : ℕ} (hL : 0 < L) : ∃ k : ℕ,
    ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.co M T (none, c₀) ≠ 0 → ∀ a, aux_sym_2578 L c₀ T a = aux_sym_7288.aux_sym_9820 M ^ k * aux_sym_2578 L c₀ (aux_sym_47 γ.1 T) (γ.1 *ᵥ a) :=
  let ⟨_, _, k, hk⟩ := hA g r M lw c₀ γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)
  ⟨k, fun T h1 h2 => (hk T h1 h2 L hL).1⟩
theorem tendsto_nhds_of_complex_lem_2 (aux_sym_8407 : aux_sym_10729) {β : ℂ → aux_sym_3628 (g + r)} {b : aux_sym_3628 (g + r)} (h : complexTendstoNhdsDef β b) {c₀ : aux_sym_6119 g M}
    (h0 : aux_sym_2832.co M b (none, c₀) ≠ 0) (L : ℕ) (a : AuxStruct24 (g + r)) :
    Tendsto (fun t : ℝ => aux_sym_2578 L c₀ (β (t * I)) a) atTop (𝓝 (aux_sym_2578 L c₀ b a)) :=
  (tendsto_nhds_of_complex_lem_20 aux_sym_8407 h _).div (tendsto_nhds_of_complex_lem_20 aux_sym_8407 h _) h0

set_option maxHeartbeats 600000 in
theorem aux_lem_800 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (hM : aux_sym_7922) (aux_sym_4430 : aux_sym_9078.aux_sym_6091.complexDef_549) (hA : auxDef_5434) (H : auxDef_1105) (aux_sym_2410 : complexDef_72)
    (hi : complexSumDef_35) : subgroupPrimeDef := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y aux_sym_3377 𝒮 Γ ρ s y k β aux_sym_5201 R i γ κ u₀ O p n₀ 𝓗 D C P o aux_sym_6534 aux_sym_1028 lp aux_sym_9034
    h_step_32902 q
  have aux_sym_2765 := l.fld_172
  have M0 := aux_lt_lem_882 lw
  have h_step_30017 := Nat.le_of_dvd M0 lw.1
  have aux_sym_9554 : Odd (p ^ n₀) := (lp.odd_of_ne_two (by omega)).pow
  have aux_sym_1175 : ∀ x : ℤ, 0 < x → x < p → IsCoprime x (p ^ n₀ : ℕ) := fun x h1 h2 => by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 lp).coprime_iff_not_dvd.2 fun d => absurd (Int.le_of_dvd h1 d)
      (not_le.2 h2)).symm.pow_right
  generalize p ^ n₀ = L at *
  have h_step_43083 := aux_sym_9554.pos
  have B := P.aux_sym_1028 i
  have B' : AuxNs364 𝒮 s y fun u => aux_sym_5466 γ.1 (β i u) := ⟨fun u hu => (AnalyticAt.comp (g := auxDef_2809 γ.1)
      (f := fun u => (β i u).1) ((h_step_14905 _ _).2 _ ((C.aux_sym_3836.aux_sym_5928.mem _ (B.2 u hu)).2 _ γ.2)).1
      (analyticAt_fst.comp (B.1 u hu))).prod (analyticAt_snd.comp (B.1 u hu)),
    fun u hu => C.aux_sym_3836.aux_sym_5928.aux_sym_940 _ γ.2 _ (B.2 u hu)⟩
  obtain ⟨e₀, he₀⟩ := sum_le_lem_334 hi lw D C
  have aux_sym_1254 : Differentiable ℂ fun u => (s : ℂ) * ex u := by unfold ex; fun_prop
  have h_step_42532 : ∀ {β : ℂ → AuxNs473 (aux_sym_4202 g r) (Fin m)}, AuxNs364 𝒮 s y β → ∀ j a E, aux_sym_8115 L a → (t.isLeft ∨ e₀ r ≤ E) →
      aux_sym_9484 s y fun u => (s * ex u) ^ E * aux_sym_2578 L c₀ (aux_sym_2646 j (β u).1) a := fun {β} B j a E h1 h2 =>
    aux_iff_lem_1464.2 ⟨fun u hu => ((aux_sym_1254.analyticAt u).pow E).mul (AnalyticAt.comp (g := fun v => aux_sym_2578 L c₀ (aux_sym_2646 j v) a)
      (f := fun u => (β u).1) (complex_analytic_lem_45 aux_sym_8407 j (aux_ne_zero_lem_509 C j (B.2 u hu)).1 (aux_ne_zero_lem_509 C j (B.2 u hu)).2.1 L a)
      (analyticAt_fst.comp (B.1 u hu))), fun u hu => he₀ _ (B.2 u hu) j L r E a h_step_43083 (sum_le_lem_424 h1) h2⟩
  have hq : (aux_sym_7026 s y u₀, q) ∈ 𝒮 := B'.2 _ o.1
  have h₀ := B.2 _ o.1
  obtain ⟨ty, -, aux_sym_3308⟩ := mvpoly_aeval_eq_lem_109 D C hq
  have le : ∀ i, O.valuation (q.2 i) ≤ 1 := fun i => by have := aux_lem_14609 aux_sym_4430 o (aux_lem_20542 D C B' i); exact this
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_ne_zero_lem_509 C true hq
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_step_29649, b, l1, aux_sym_1247⟩ := aux_sym_1028
    obtain ⟨c', 𝒯, aux_sym_1573, -⟩ := lw.2.1 g (.inl rfl)
    obtain ⟨_, -, lc⟩ := aux_lem_23270 aux_sym_8407 aux_sym_4430 (hM g r M c' 𝒯 aux_sym_1573) D C B
    have h_step_6212 : q.2 I.ζ = aux_sym_7288.aux_sym_9820 M := (C.aux_sym_8060 _ hq).1.2.2.2.2.1
    have h_step_18915 : O.valuation (aux_sym_7288.aux_sym_9820 M) = 1 := aux_sym_9078.aux_sym_6397.aux_eq_lem_12235 _ (by positivity) (aux_eq_lem_2796 M0)
    have h_step_13156 : ∀ k : ℕ, aux_sym_9484 s y fun _ => aux_sym_7288.aux_sym_9820 M ^ k := fun k =>
      aux_lem_11374 (aux_lem_26034 (aux_lem_20542 D C B I.ζ) fun u hu => (C.aux_sym_8060 _ (B.2 u hu)).1.2.2.2.2.1) k
    have aux_sym_2105 : ∀ j a, aux_sym_8115 L a → aux_sym_9484 s y fun u => aux_sym_2578 L c₀ (aux_sym_2646 j (β i u).1) a := fun j a h =>
      aux_lem_26034 (h_step_42532 B j a 0 h (.inl rfl)) fun u _ => by rw [pow_zero, one_mul]
    have aux_sym_2891 : AuxStruct23 M (ρ false γ)⁻¹ := map_inv (ρ false) γ ▸ C.st false γ⁻¹
    have aux_sym_6198 : AuxStruct23 M (ρ true γ * κ * (ρ false γ)⁻¹) := aux_lem_33443 l hA lw (aux_lem_33443 l hA lw (C.st _ _) h_step_29649) aux_sym_2891
    obtain ⟨k₁, aux_sym_7167⟩ := aux_ne_zero_lem_943 hA lw c₀ aux_sym_2891 h_step_43083
    obtain ⟨k₂, aux_sym_4350⟩ := aux_ne_zero_lem_943 hA lw c₀ h_step_29649 h_step_43083
    obtain ⟨k₃, aux_sym_725⟩ := aux_ne_zero_lem_943 hA lw c₀ (C.st true γ) h_step_43083
    have back : aux_sym_47 (ρ false γ)⁻¹.1 (aux_sym_2646 false q.1) = aux_sym_2646 false (β i u₀).1 := by
      have a1 := aux_eq_lem_684 h_step_14905 aux_sym_2765 C γ⁻¹ hq false
      have a2 := aux_sym_561 h_step_14905 C γ⁻¹ γ h₀
      rw [inv_mul_cancel] at a2
      rw [← map_inv, ← a1]
      exact congrArg (aux_sym_2646 false) ((congrArg Prod.fst a2).symm.trans (h_step_14905 _ _).1)
    have rel : ∀ x, aux_sym_8115 L x → O.valuation (aux_sym_2578 L c₀ (aux_sym_2646 false q.1) x - aux_sym_7288.aux_sym_9820 M ^ (k₁ + k₂ + k₃) *
        aux_sym_2578 L c₀ (aux_sym_2646 true q.1) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x hx => by
      rw [aux_sym_7167 _ (aux_ne_zero_lem_509 C false hq).1 (aux_ne_zero_lem_509 C false hq).2.1, back, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec,
        ← mulVec_mulVec, pow_add, mul_assoc, show aux_sym_2646 true q.1 = _ from aux_eq_lem_684 h_step_14905 aux_sym_2765 C γ h₀ true,
        ← aux_sym_725 _ (aux_ne_zero_lem_509 C true h₀).1 (aux_ne_zero_lem_509 C true h₀).2.1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_step_18915, one_pow,
        one_mul]
      have ha := (aux_iff_lem_1978 hA lw aux_sym_2891).2 hx
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a at ha
      have t0 := (tendsto_nhds_of_complex_lem_2 aux_sym_8407 l1 (lc _ _ l1).1 L a).sub
        ((tendsto_nhds_of_complex_lem_2 aux_sym_8407 aux_sym_1247 (lc _ _ aux_sym_1247).1 L (κ.1 *ᵥ a)).const_mul (aux_sym_7288.aux_sym_9820 M ^ k₂))
      rw [← aux_sym_4350 _ l1.1 (lc _ _ l1).1, sub_self] at t0
      have := lt_of_tendsto_nhds_lem aux_sym_4430 o (aux_lem_17835 (aux_sym_2105 false a ha) (aux_lem_21917 (h_step_13156 k₂) (aux_sym_2105 true _ ((aux_iff_lem_1978 hA lw h_step_29649).2 ha)))) t0
      exact this
    rw [h_step_6212]
    refine ⟨?_, fun h => ⟨_, aux_sym_6198, ⟨_, rel⟩, h⟩⟩
    rintro ⟨γ', s', ⟨k', aux_sym_7245⟩, h⟩
    have h0 : aux_sym_7288.aux_sym_9820 M ^ (k₁ + k₂ + k₃) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hML : (M * L : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 h_step_43083.ne')
    refine h_step_32902 _ _ ⟨1, isCoprime_one_left, fun _ => rfl, ?_⟩ h
    rw [one_smul]
    refine (aux_sym_2410 g r M L c₀ lw.1 aux_sym_9554 _ t1 (aux_sym_7288.aux_sym_9820 M ^ k' / aux_sym_7288.aux_sym_9820 M ^ (k₁ + k₂ + k₃)) O _ _
      (aux_sym_9398 (by have := aux_lem_14609 aux_sym_4430 o (complex_lem_6 (M * L)); push_cast at this; exact this)
        (by have := aux_lem_14609 aux_sym_4430 o (complex_lem_6 (M * L)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hML))
      (by rw [map_div₀, map_pow, map_pow, h_step_18915]; simp)
      ⟨fun c => aux_sym_9222 c ▸ (O.valuation_le_one_iff _).1 (le _), U, ty.1, fun c hc =>
        aux_sym_9222 c ▸ eq_of_complex_finset_lem_3 (le _) (fun _ => le _) ty.2.2.1 hc⟩ (aux_lem_11129 hA lw aux_sym_6198 L) (aux_lem_11129 hA lw s' L) fun x hx => ?_).1
    have := O.valuation.map_sub_lt (aux_sym_7245 x hx) (rel x hx)
    rwa [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (aux_sym_7288.aux_sym_9820 M ^ k') h0, mul_assoc (aux_sym_7288.aux_sym_9820 M ^ (k₁ + k₂ + k₃)), ← mul_sub,
      map_mul, map_pow, h_step_18915,
      one_pow, one_mul] at this
  · obtain ⟨Q, -, hQ⟩ := D.div
    have aux_sym_8790 : (s : ℂ) * ex u₀ = q.2 I.z * MvPolynomial.aeval q.2 Q := aux_sym_3308 Q hQ
    have aux_sym_6643 : (s : ℂ) * ex u₀ ≠ 0 := aux_ne_zero_lem_977 C hq
    have z0 : q.2 I.z ≠ 0 := left_ne_zero_of_mul (aux_sym_8790 ▸ aux_sym_6643)
    have aux_sym_7481 : aux_sym_9484 s y fun u => (s : ℂ) * ex u := aux_iff_lem_1464.2 ⟨fun u _ => aux_sym_1254.analyticAt u, fun u _ => aux_sym_3096.aux_sym_1568 (aux_sym_7026 s y u) none⟩
    have aux_sym_2220 : complexTendstoNhdsDef_5 (fun u => (s : ℂ) * ex u) 1 := ⟨s, ofReal_ne_zero.2 P.pos.ne', tendsto_const_nhds.congr fun u => by
      rw [Rat.cast_one, one_mul, mul_div_cancel_right₀ _ (AuxNs2418.aux_ne_zero_lem_866 u)]⟩
    have wz : O.valuation (s * ex u₀) ≤ O.valuation (q.2 I.z) := by
      rw [aux_sym_8790, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
        (aux_sym_3096.aux_sym_8037 O (fun i => (O.valuation_le_one_iff _).1 (le i)) Q))
    have aux_sym_6713 : 0 < O.valuation (s * ex u₀) := zero_lt_iff.2 ((map_ne_zero _).2 aux_sym_6643)
    have g1 : O.valuation (s * ex u₀) ≠ 1 := (lt_of_le_of_lt wz aux_sym_6534).ne
    have az := aux_lem_20542 D C B I.z
    obtain ⟨s₀, s0, sz⟩ := aux_sym_4430 _ s y _ az ⟨u₀, o.1, z0⟩
    have h_step_11728 : aux_sym_7121 (O.valuation (s * ex u₀)) (O.valuation (q.2 I.z)) s₀ := of_complex_lem_586 o aux_sym_7481 aux_sym_2220 az s0 sz
    have s1 : s₀ ≤ 1 := (o.2.2 _ _ _ _ aux_sym_7481 az aux_sym_2220 sz).1 wz
    have s2 : 0 < s₀ := not_le.1 fun h => absurd aux_sym_6534 (not_lt.2 (by
      simpa using (o.2.2 _ _ _ _ (aux_sym_9078.aux_sym_6091.of_complex_lem_350 s y).1 az (aux_sym_9078.aux_sym_6091.of_complex_lem_350 s y).2 sz).2 h))
    obtain ⟨e0, e1, e2⟩ := P.aux_sym_5201 i
    obtain ⟨μ, hμ⟩ := AuxNs2418.eq_of_complex_lem_1089 (w := 0) (T := aux_sym_5201 i) sz fun u a => by
      rw [e2 u a, ← Int.cast_zero, Rat.cast_intCast, AuxNs2418.aux_lem_5761, one_mul]; rfl
    rw [add_zero] at hμ
    have aux_sym_7699 : aux_sym_5201 i ≤ Y := by exact_mod_cast e1
    have aux_sym_3731 : 0 < μ := by
      have : (0 : ℚ) < μ := hμ ▸ mul_pos s2 (by exact_mod_cast e0)
      exact_mod_cast this
    have μ1 : μ ≤ aux_sym_5201 i := by
      have : (μ : ℚ) ≤ aux_sym_5201 i := hμ ▸ mul_le_of_le_one_left (by positivity) s1
      exact_mod_cast this
    have c2 := aux_sym_1175 2 two_pos (by omega)
    have aux_sym_1713 : IsCoprime (-2 * μ) L := c2.neg_left.mul_left (aux_sym_1175 μ aux_sym_3731 (by omega))
    have aux_sym_3783 : ρ true (γ * R i * γ⁻¹) = ρ true γ * ρ true (R i) * (ρ true γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨aux_sym_10146, aux_sym_10046⟩ := aux_sym_9078.aux_sym_6091.R.aux_eq_zero_lem_783 (ρ true γ) _ (P.aux_sym_3790 i true).1 (P.aux_sym_3790 i true).2
    rw [← aux_sym_3783] at aux_sym_10146 aux_sym_10046
    have ord : ∀ a η, aux_sym_5109 L a → aux_sym_2578 L c₀ (aux_sym_2646 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η) ≠ 0 → ∃ σ : ℚ, ∀ (D : ℕ) (k : ℤ),
        (O.valuation (aux_sym_2578 L c₀ (aux_sym_2646 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η)) ^ D = O.valuation (q.2 I.z) ^ k ↔
          D * σ = k * s₀) ∧ (D * σ = k * s₀ → aux_sym_10966 L ((ρ true (γ * R i * γ⁻¹)).1 - 1) (-2 * μ) a D k) := fun a η ha h0 => by
      have aux_sym_5436 := h_step_42532 B' true _ _ (aux_lem_31880 ha (2 * L) η) (.inr le_rfl)
      obtain ⟨σ, h_step_6593, aux_sym_6198⟩ := aux_sym_4430 _ s y _ aux_sym_5436 ⟨u₀, o.1, mul_ne_zero (pow_ne_zero _ aux_sym_6643) h0⟩
      have v : aux_sym_7121 (O.valuation (s * ex u₀)) (O.valuation (s * ex u₀) ^ e₀ r *
          O.valuation (aux_sym_2578 L c₀ (aux_sym_2646 true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η))) σ := by
        rw [← map_pow, ← map_mul]; exact of_complex_lem_586 o aux_sym_7481 aux_sym_2220 aux_sym_5436 h_step_6593 aux_sym_6198
      refine ⟨_, fun D k => ⟨aux_iff_lem_832 aux_sym_6713 g1 (aux_lem_25704 aux_sym_6713 v) h_step_11728 D k, of_complex_lem_441 hA H lw (e := aux_sym_5201 i)
        (τ := fun u => aux_sym_2646 true (aux_sym_5466 γ.1 (β i u)).1) (C.st true _) aux_sym_10146 h_step_43083 (c2.mul_left (aux_sym_1175 M (by omega) (by omega)))
        (fun u hu => ⟨(aux_ne_zero_lem_509 C true (B'.2 u hu)).1, (aux_ne_zero_lem_509 C true (B'.2 u hu)).2.1, ?_⟩) hμ (of_complex_lem_452 P.pos aux_sym_6198)⟩⟩
      have a1 := aux_sym_561 h_step_14905 C γ (R i) (B.2 u hu)
      have a2 := aux_sym_561 h_step_14905 C (γ * R i * γ⁻¹) γ (B.2 u hu)
      rw [inv_mul_cancel_right, a1] at a2
      refine Eq.trans ?_ (aux_eq_lem_684 h_step_14905 aux_sym_2765 C (γ * R i * γ⁻¹) (B'.2 u hu) true)
      rw [e2 u hu]
      exact congrArg (fun x : AuxNs473 (aux_sym_4202 g r) (Fin m) => aux_sym_2646 true x.1) a2
    constructor
    · rintro ⟨N', s', h1, h2, h3, h4⟩
      have aux_sym_3308 := aux_lem_17769 (A := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1) - (-2 * μ) • N') h_step_43083 c2 (fun a b => by
        generalize (ρ true (γ * R i * γ⁻¹)).1 - 1 = ν at aux_sym_10046
        rw [show (s' • ν - (-2 * μ) • N')ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * (s' • ν - (-2 * μ) • N') =
          s' • (νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν) +
            (2 * μ) • (N'ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N') by
            simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
          show νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν = 0 from aux_sym_10046, smul_zero, zero_add]
        exact (h2.1 a b).mul_left _) fun a ha => by
        obtain ⟨η, D', k', ⟨d0, d1⟩, d2⟩ := h4 a ha
        obtain ⟨σ, hσ⟩ := ord a η ha fun e => by
          rw [e, map_zero, zero_pow d0.ne'] at d1
          exact zpow_ne_zero k' ((map_ne_zero _).2 z0) d1.symm
        exact aux_lem_13886 d0 ((hσ D' k').2 ((hσ D' k').1.1 d1)) d2
      exact h_step_32902 ((ρ true (γ * R i * γ⁻¹)).1 - 1) _ (aux_lem_7023 (y := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1))
        (aux_lem_30491 ⟨s', h1, by simp, AuxNs6879.aux_iff_lem_1224.2 rfl⟩) ⟨_, aux_sym_1713, by simp, aux_sym_3308⟩) h3
    · refine fun h => ⟨(ρ true (γ * R i * γ⁻¹)).1 - 1, _, aux_sym_1713, ⟨fun a b => ?_, fun j a => ?_⟩, h, fun a ha => ?_⟩
      · exact Dvd.intro 0 ((mul_zero _).trans (congrFun (congrFun aux_sym_10046 a) b).symm)
      · rw [sub_mulVec, one_mulVec, (C.aux_sym_3836.grp _).2.2 true j, sub_self]; exact dvd_zero _
      · obtain ⟨η, hη⟩ := (aux_sym_2832.aux_sym_6397.aux_lem_32302 H h_step_43083.ne' t1 t2).2 ((4 : ℤ) • a)
        obtain ⟨σ, hσ⟩ := ord a η ha hη
        have e : ((σ / s₀).den : ℚ) * σ = (σ / s₀).num * s₀ := by
          rw [← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ s2.ne']
        exact ⟨η, _, _, ⟨(σ / s₀).pos, (hσ _ _).1.2 e⟩, (hσ _ _).2 e⟩
end aux_sym_2832.aux_sym_7288.aux_sym_2249
