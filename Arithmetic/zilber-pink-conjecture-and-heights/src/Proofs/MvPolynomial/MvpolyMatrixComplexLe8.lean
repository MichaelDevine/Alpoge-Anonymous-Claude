import Proofs.MvPolynomial.MvpolyMatrixComplex54
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}

theorem aux_le_lem_7719 (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem exp_le_lem_339 (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem aux_sym_6178 : auxDef_1341 := by
  classical
  intro aux_sym_4350 _ aux_sym_3181 aux_sym_4865 aux_sym_10578 short aux_sym_2347 ch aux_sym_10044 aux_sym_1028 aux_sym_3679 ind bp h_step_39952 aux_sym_425 g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := aux_le_lem_7719 c₁ C c₀
  obtain ⟨_, -, aux_sym_10280⟩ := aux_sym_2347 g
  obtain ⟨_, -, E2⟩ := aux_sym_2347 (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX aux_sym_2965 hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, aux_sym_6544⟩ := hc X hX
  have hF := aux_sym_425 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, aux_sym_8036, hD, ho, hfin, hnon, hcard, hsep, aux_sym_8683⟩ :=
    bp d h X hX aux_sym_2965 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := aux_sym_8036 a (mem_ball_self hε) I aux_mem_lem_199
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_step_40752 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_6258, hc0, hR, hk, h_step_39849, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_step_40752))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (aux_sym_3181 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (aux_sym_10578 _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_step_35208 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have aux_sym_2909 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_step_43665 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_step_39105 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_step_5869 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_step_43665 h_step_39105 h_step_5869 n1
  generalize X ^ c = W at n1 aux_sym_6544 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_37071 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_step_10441 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have aux_sym_9068 := (exp_le_lem_339 k 0 V h_step_43665 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, aux_sym_6589⟩ := h_step_39952 g
  have han : ∀ j (D : Set (complexDef_360 (g + g))), AnalyticOnNhd ℂ (auxDef_10143 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = auxDef_4909 fun j => auxDef_10143 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (aux_sym_6589 v).1]
  have hm : ∀ p ∈ S, ∀ j, auxDef_10143 j p.2.1 ∈ aux_sym_7103 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, auxDef_10143 j (auxDef_2809 γ.1 p.2.1) = auxDef_2809 (ρ j γ) (auxDef_10143 j p.2.1) := fun p hp γ j => by
    have := ((aux_sym_6589 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (aux_sym_6589 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (auxDef_10143 j p.2.1)) (sym (auxDef_10143 j q.2.1)) := fun p hp q hq κ hκ =>
    ((aux_sym_6589 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨h_step_30717, h₀⟩ := h_step_39849 0 (mem_ball_self h_step_6258.1)
  obtain ⟨ε', hε', h_step_42453⟩ := aux_sym_3679 _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_step_26692 := aux_sym_8036 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : aux_sym_7026 r y I ∈ ball (aux_sym_7026 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_step_16030, h_step_42392⟩ := aux_sym_1028 _ d e _ S Γ X r y hS hH hO h_step_26692
  obtain ⟨T₀, hT₀, hTS, h_step_44808⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AuxNs364 S r y β ∧ β I = aux_sym_5466 γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', aux_sym_7858⟩ := h_step_42453 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_step_16030 I aux_mem_lem_199 _ (hS.aux_sym_940 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_step_6258).1 a' hst).2.1
    rw [hc0, e0] at e2
    have aux_sym_755 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) aux_sym_7858).2.2.2.1 γ
    rw [← aux_eq_lem_10794 aux_sym_4350 γ _ (hH _ hq'), ← aux_eq_lem_10794 aux_sym_4350 γ _ (hH _ hq)] at aux_sym_755
    have aux_sym_6595 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.aux_sym_940 γ hγ _ hq'))).2 _ h_step_10441 e2).2.2.1 3 _ zero_le_three aux_sym_755
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.aux_sym_940 γ hγ _ hq))).2 _ (by linarith) aux_sym_6595).2.1 _ aux_sym_9068
  choose β γ hγ hβ h_step_45110 h_step_8540 using h1
  have h2 := fun i => (h_step_42392 _ (hβ i)).2
  choose aux_sym_5201 T hT hp0 hpX hper using h2
  have hM := fun i j => aux_sym_10044 g (aux_sym_5201 i) (fun u => auxDef_10143 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (complex_lem_293 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (auxDef_10143 j (a₀.β 0)) ∈ aux_sym_5808 g := hm _ h₀
  have hsa : ∀ v ∈ aux_sym_7103 g, ∀ δ : aux_sym_5458 g, aux_sym_47 δ.1 (sym v) ∈ aux_sym_5808 g := fun v aux_sym_6589 δ => by
    rw [← aux_eq_lem_10794 aux_sym_4350 δ v aux_sym_6589]
    exact ((aux_sym_4350 g).2.2.2 δ v aux_sym_6589).2.1
  have h_step_28227 : (a₀.map (auxDef_10143 false)).aux_decl_7 :=
    (((ch _ 0 a₀ h_step_6258).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, aux_sym_5201, fun i => ⟨T i, hT i⟩, _, a₀.map (auxDef_10143 false), fun j => sym (auxDef_10143 j (a₀.β 0)),
    ⟨hind, hr, h_step_26692, hT₀, hβ, fun β' hβ' => ?_, h_step_16030, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_step_28227, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_step_40041 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I aux_mem_lem_199
    obtain ⟨δ, hδ, hmem⟩ := h_step_44808 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_42392 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_step_45110, Equiv.symm_apply_apply, ← aux_eq_lem_9531 aux_sym_4350 _ _ _ (hH _ hq), aux_eq_lem_6990 aux_sym_4350 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_step_6258).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_step_28227).1 _ s1).1).2.1 ((a₀.map (auxDef_10143 false)).map (auxDef_2809 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := h_step_39849 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (aux_sym_4865 _ Unit AuxStruct17 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((aux_sym_4865 _ Unit AuxStruct17 (fun _ _ => True) k 1 _ _ (a₀.map (auxDef_10143 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (auxDef_2809 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_step_6258).1 _ hδ).2.1
    rw [hc0] at e2
    have aux_sym_7858 : Eqv (2 ^ k) (sym (auxDef_10143 j (a₀.β 0))) (sym (auxDef_10143 j (auxDef_2809 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.aux_sym_940 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, aux_eq_lem_10794 aux_sym_4350 _ _ (hm _ h₀ j)] at aux_sym_7858
    exact (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h_step_10441 aux_sym_7858).2.1 _
      (le_trans (by linarith) (aux_sym_9068.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := h_step_39849 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (aux_sym_8683 m Q hQ h_step_40041)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := aux_sym_8683 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← aux_eq_lem_10794 aux_sym_4350 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 aux_sym_6544)
  · have hI := (hβ i).2 I aux_mem_lem_199
    have e1 : Eqv (Real.exp V) (sym (auxDef_10143 j (a₀.β 0))) (sym (auxDef_10143 j (β i I).1)) := hE _ h₀ _ hI _ (h_step_8540 i) j
    have h_step_52889 : sym (auxDef_10143 j (β i I).1) ∈ aux_sym_5808 g := hm _ hI j
    have hp := (exp_le_lem_339 k (aux_sym_5201 i) V h_step_43665 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ aux_sym_5201 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((aux_sym_10280 _ (hs₀ j)).2.2.2 _ h_step_52889).2 _ hV1 e1
    have h_step_29830 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((aux_sym_10280 _ h_step_52889).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have aux_sym_7858 := (((aux_sym_10280 _ h_step_52889).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have aux_sym_755 := (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_step_29830 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le aux_sym_7858
      exact (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_step_29830 hV1) aux_sym_755).2.1 _ hVW
    · have e2 := (((aux_sym_10280 _ h_step_52889).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((aux_sym_5201 i : ℝ) - 2)]) hp)
      exact (((aux_sym_10280 _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_step_29830 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ h_step_37071

end aux_sym_9078.aux_sym_6091
