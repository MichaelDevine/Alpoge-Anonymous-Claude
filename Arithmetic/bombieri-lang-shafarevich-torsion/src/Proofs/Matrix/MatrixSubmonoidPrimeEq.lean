import Proofs.Matrix.MatrixSubmoduleLinearMap4
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_sym_10662 (aux_sym_1247 : AuxNs459) (β α : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 (β * α).1 τ = aux_sym_47 β.1 (aux_sym_47 α.1 τ) := by
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := aux_sym_1247 g
  rw [a1, a1, a1, Submonoid.coe_mul, aux_sym_2869]
  exact ((aux_sym_6438 _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem aux_sym_324 (aux_sym_1247 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  rw [(aux_sym_1247 g).1, show aux_sym_345 (1 : aux_sym_5458 g).1 = 1 from aux_eq_lem_1694 (R := ℚ)]; exact ((aux_sym_1247 g).2.2.1 τ).1
theorem aux_eq_lem_8186 {G : Type} [Group G] (α : aux_sym_5458 g) (ρ : G →* aux_sym_5458 g) (γ : G) : auxDef_6215 α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem aux_lem_26520 {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    aux_sym_907 K c q → aux_sym_907 K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem aux_lem_30828 {τ : aux_sym_3628 g} {Y Y' : ℝ} (h : Y ≤ Y') : aux_sym_270 τ Y → aux_sym_270 τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem exp_le_lem_26 {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem aux_lem_21506 {x : aux_decl_822 g ℤ} (h : aux_sym_4569 4 (x - 1)) : ∃ z : aux_decl_822 g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem aux_decl_635 {G : Type} [Group G] (σ σ' : G →* aux_sym_5458 g) (h : ∀ γ, AuxNs1940 4 (σ γ).1 1) (h' : ∀ γ, AuxNs1940 4 (σ' γ).1 1)
    (y : aux_decl_822 g ℤ) : auxDef_8998 fun γ => auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := aux_lem_21506 (aux_lem_4641 _ (h γ))
  obtain ⟨q, hq⟩ := aux_lem_21506 (aux_lem_4641 _ (aux_lem_17349 _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, aux_eq_lem_740, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (aux_sym_4680 : auxDef_12405) (gp : auxDef_144) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* aux_sym_5458 g) (A : Set G)
    (y : aux_decl_822 g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, AuxNs1940 4 (σ γ).1 1) → (∀ γ, AuxNs1940 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → aux_sym_5701 (Real.exp Y ^ c₁) y → AuxStruct242 σ A (Real.exp Y ^ c₁) → AuxStruct242 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ aux_sym_2733 → ∀ v v' : aux_decl_822 g ℤ, ((∀ γ, aux_sym_4569 l (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ * v - v' * (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹))) →
        l ∣ m) → aux_sym_907 K c fun γ => aux_sym_4569 l (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ * v - v' * (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, aux_sym_4680⟩ := aux_sym_4680 g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := aux_le_lem_373 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 aux_sym_1112 => ?_⟩
  obtain ⟨b, -⟩ := aux_sym_4680 G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (aux_decl_635 σ σ' f f' y) (hB.trans (aux_le_lem_10351 hB _))
    fun k γ hw => aux_lem_804 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * aux_sym_2733, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul aux_sym_1112 aux_sym_6544 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (aux_sym_1186 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (aux_lem_26520 (fun _ k => k) (by omega))

theorem aux_sym_8430 (en : auxDef_11421) (aux_sym_10007 : aux_sym_7279) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ),
    AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, auxDef_4041 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → aux_sym_270 (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, aux_sym_10007⟩ := aux_sym_10007 g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, h_step_36266, N, h1, h2, h3, h4⟩ := aux_sym_10007 G ρ 𝒯 A a τ₀ Y D hb
  refine aux_lem_30828 ?_ (en G ρ 𝒯 𝔥 h_step_36266 N D.aux_sym_425 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have aux_sym_10106 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem aux_decl_373 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := aux_le_lem_373 C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem aux_sym_7970 : auxDef_5433 := fun aux_sym_1247 aux_sym_9088 aux_sym_2347 _ aux_sym_4680 aux_sym_9222 gp r2 en aux_sym_10007 aux_sym_3577 g c₀ => by
  obtain ⟨C, hC, aux_sym_2347⟩ := aux_sym_2347 g
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  obtain ⟨c₁, sz⟩ := aux_decl_373 C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin aux_sym_4680 gp g c₁ c₂
  obtain ⟨c₄, aux_sym_8430⟩ := aux_sym_8430 en aux_sym_10007 g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_step_37955 => ?_⟩
  have D' := (aux_sym_3577 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (aux_sym_3577 g).2 α _ ha.1.1
  obtain ⟨h_step_36266, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (aux_sym_9222 𝔥 _ N v ((aux_sym_9088 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_36266 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_le_lem_26 D'.two
  obtain ⟨aux_sym_7014, -, aux_sym_2634, aux_sym_6603⟩ := sz _ hE
  have m0 := D.aux_sym_425.mem _ D.base.2.2.2.1 false
  have m1 := (aux_eq_lem_16387 aux_sym_1247 α m0).1
  have hb' := aux_lem_804 hb le
  have aux_sym_2926 : ∀ γ : aux_sym_5458 g, Eqv (Real.exp (Y + 1)) (aux_sym_47 α.1 (τ₀ false)) (aux_sym_47 γ.1 (aux_sym_47 α.1 (τ₀ false))) → _ := fun γ h =>
    (((aux_sym_2347 _ m1).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : AuxStruct242 (auxDef_6215 α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨aux_lem_804 (aux_sym_2926 _ (D'.eq x hx false)).1 aux_sym_2634, aux_lem_804 (aux_sym_2926 _ (D'.eq x hx false)).2 aux_sym_2634⟩
  have e : ∀ γ, (auxDef_6215 α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, aux_eq_lem_12303]; rfl
  have aux_sym_1120 : aux_sym_5701 (Real.exp (Y + 1) ^ c₁) (aux_decl_677 ((auxDef_6215 α (ρ false) T).1 - 1)) := by
    refine aux_lem_804 (aux_lem_29361 (aux_lem_3376 (aux_sym_2926 _ ?_).1 aux_lem_5066)) aux_sym_6603
    have k := (((aux_sym_2347 _ m0).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 _ m0).1).2 _ (by linarith [exp_le_lem_26 hY]) hT).2.1 _ le
    have := (((aux_sym_2347 _ m0).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← aux_sym_10662 aux_sym_1247 _ _ m0, aux_eq_lem_8186, inv_mul_cancel_right, aux_sym_10662 aux_sym_1247 _ _ m0]
  refine (r2 G _ _ A _ T h_step_36266 N _ D'.aux_sym_425 D.gen (hE.trans aux_sym_7014) sh aux_sym_1120 (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((aux_sym_9088 g _).2.1 h_step_36266 ha'.1).1 hp' (hN.trans (le.trans aux_sym_7014))).imp
    (fun h => g1 _ (aux_lem_30828 (up hY (by omega)) (aux_sym_8430 G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ h_step_36266 ha' h)))
    fun ⟨m, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ => ?_
  · simpa [aux_eq_lem_8186] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * aux_eq_lem_10173 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : aux_sym_5458 g, aux_sym_2041 ℤ γ = γ.1 := fun γ => by ext; simp [aux_sym_2041]
    have := aux_lem_31153 α _ h_step_37955
    rwa [auxDef_13176, z, z] at this
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := fin G _ _ A _ _ K m D.gen (D'.aux_sym_425.four false) (D'.aux_sym_425.four false) D'.two
      (hE.trans aux_sym_7014) aux_sym_1120 sh sh aux_sym_5336 aux_sym_5555
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans (Real.exp_le_exp.2 ?_), fun l hl hd => aux_lem_26520 (fun γ h => ?_) (by omega)
      (aux_sym_1186 l hl hd _ _ fun h => aux_sym_3657 l fun γ => by simpa only [aux_eq_lem_11791] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [aux_eq_lem_11791, e, ← aux_eq_lem_4824]
      convert of_matrix_lem_129 (of_matrix_lem_354 (auxDef_6169 α) h) (auxDef_6169 α⁻¹) using 1
      generalize aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) auxDef_6169 α * x * aux_eq_lem_2144 α * v * auxDef_6169 α⁻¹ - auxDef_6169 α * v * aux_eq_lem_2144 α * x * auxDef_6169 α⁻¹

theorem aux_sym_3211 : auxDef_2742 := fun aux_sym_1247 aux_sym_9088 aux_sym_2347 _ aux_sym_4680 aux_sym_9222 gp aux_sym_3081 r1 en aux_sym_10007 aux_sym_3577 g c₀ => by
  obtain ⟨C, hC, aux_sym_2347⟩ := aux_sym_2347 g
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  obtain ⟨c₁, sz⟩ := aux_decl_373 C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin aux_sym_4680 gp g c₁ c₂
  obtain ⟨c₄, aux_sym_8430⟩ := aux_sym_8430 en aux_sym_10007 g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN aux_sym_9404 cl q0 aux_sym_1323 ne => ?_⟩
  let β : Bool → aux_sym_5458 g := fun j => cond j (α * κ⁻¹) α
  have D' := (aux_sym_3577 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (aux_sym_3577 g).2 α _ ha.1.1
  obtain ⟨h_step_36266, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (aux_sym_9222 𝔥 _ N v ((aux_sym_9088 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_36266 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_le_lem_26 D'.two
  have h_step_42058 : 1 ≤ Real.exp Y := by linarith [exp_le_lem_26 hY]
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, -⟩ := sz _ hE
  have m0 := D.aux_sym_425.mem _ D.base.2.2.2.1
  have m1 := D'.aux_sym_425.mem _ D'.base.2.2.2.1
  have mb' := (aux_eq_lem_16387 aux_sym_1247 α aux_sym_9404).1
  have mk := (aux_eq_lem_16387 aux_sym_1247 κ aux_sym_9404).1
  have aux_sym_8738 : aux_sym_47 (α * κ⁻¹).1 (aux_sym_47 κ.1 b) = aux_sym_47 α.1 b := by rw [← aux_sym_10662 aux_sym_1247 _ _ aux_sym_9404, inv_mul_cancel_right]
  have hb' := aux_lem_804 hb le
  have aux_sym_8407 := (((aux_sym_2347 _ (m1 false)).2.2.2 _ mb').2 _ h_step_42058 ((((aux_sym_2347 _ (m0 false)).2.2.2 _ aux_sym_9404).2 _ h_step_42058 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have aux_sym_1492 := (((aux_sym_2347 _ (m0 true)).2.2.2 _ mk).2 _ h_step_42058 aux_sym_1323).2.2.2.1 (α * κ⁻¹)
  rw [aux_sym_8738] at aux_sym_1492
  have aux_sym_6691 := aux_lem_804 ((((aux_sym_2347 _ mb').2.2.2 _ (m1 true)).2 _ h_step_42058
    (((aux_sym_2347 _ (m1 true)).2.2.2 _ mb').2 _ h_step_42058 aux_sym_1492).1).2.2.2.2.1 _ aux_sym_8407)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have aux_sym_2926 : ∀ j, ∀ x ∈ A, ∀ B, aux_sym_5701 B (aux_sym_822 (aux_sym_192 β τ₀ j)) → _ := fun j x hx B h =>
    (((aux_sym_2347 _ (m1 j)).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, AuxStruct242 (auxDef_6215 (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨aux_lem_804 (aux_sym_2926 false x hx _ hb').1 aux_sym_2634, aux_lem_804 (aux_sym_2926 false x hx _ hb').2 aux_sym_2634⟩
    · exact ⟨aux_lem_804 (aux_sym_2926 true x hx _ aux_sym_6691).1 aux_sym_619, aux_lem_804 (aux_sym_2926 true x hx _ aux_sym_6691).2 aux_sym_619⟩
  have h_step_55972 : (fun _ => aux_sym_47 α.1 b) ∈ closure (aux_sym_192 β '' 𝒯) := by
    have co : ContinuousOn (aux_sym_192 β) {τ | ∀ j, τ j ∈ aux_sym_5808 g} := continuousOn_pi.2 fun j => by
      simp only [aux_sym_192, (aux_sym_1247 g).1]
      exact ((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (aux_sym_47 κ.1 b) b) (by rintro (_ | _); exacts [aux_sym_9404, mk])).mono
      D.aux_sym_425.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact aux_sym_8738.symm
  have hs' : aux_sym_192 β s ∈ aux_sym_192 β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ h_step_36266 N _ ((aux_sym_3081 g).2 G _ _ D'.aux_sym_425).1 D.gen (hE.trans aux_sym_7014) sh ⟨h_step_55972, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.aux_sym_425.mem _ hs'⟩ ((aux_sym_9088 g _).2.1 h_step_36266 ha'.1).1 hp' (hN.trans (le.trans aux_sym_7014)) fun h => ne ?_).imp
    (fun h => g1 _ (aux_lem_30828 (up hY (by omega)) (aux_sym_8430 G _ _ A _ _ _ D' hb' _ hs' h_step_36266 ha' h)))
    fun ⟨m, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ => ?_
  · have : aux_sym_47 (κ * α⁻¹).1 (aux_sym_47 (α * κ⁻¹).1 (s true)) = aux_sym_47 (κ * α⁻¹).1 (aux_sym_47 α.1 (s false)) := congrArg _ h
    rwa [← aux_sym_10662 aux_sym_1247 _ _ (D.aux_sym_425.mem s hs _), ← aux_sym_10662 aux_sym_1247 _ _ (D.aux_sym_425.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, aux_sym_324 aux_sym_1247] at this
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := fin G _ _ A 1 _ K m D.gen (D'.aux_sym_425.four true) (D'.aux_sym_425.four false) D'.two
      (hE.trans aux_sym_7014) (aux_lem_804 aux_lem_5066 (by linarith)) (sh true) (sh false) aux_sym_5336 aux_sym_5555
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => aux_lem_26520 (fun γ h => ?_) (by omega)
      (aux_sym_1186 l hl hd _ (auxDef_6169 (α * κ⁻¹) * v' * auxDef_6169 (α * κ⁻¹)⁻¹) fun h => aux_sym_3657 l _ fun γ => by
        simpa only [mul_one, ← aux_eq_lem_740] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : auxDef_6169 (auxDef_6215 (β true) (ρ true) γ) * 1 * auxDef_6169 (auxDef_6215 (β false) (ρ false) γ)⁻¹ =
          auxDef_6169 (α * κ⁻¹) * auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹) * auxDef_6169 α⁻¹ := by
        simp only [mul_one, ← aux_eq_lem_740, aux_eq_lem_8186, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert of_matrix_lem_129 (of_matrix_lem_354 (auxDef_6169 (α * κ⁻¹)) h) (auxDef_6169 α⁻¹) using 1
      generalize auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) auxDef_6169 δ * x * aux_eq_lem_2144 α * v * auxDef_6169 α⁻¹ - auxDef_6169 δ * v' * aux_eq_lem_2144 δ * x * auxDef_6169 α⁻¹

end aux_sym_9078.aux_sym_6091.G
