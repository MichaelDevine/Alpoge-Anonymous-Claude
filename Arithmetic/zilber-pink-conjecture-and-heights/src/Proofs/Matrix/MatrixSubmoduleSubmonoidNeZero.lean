import Proofs.Matrix.MatrixSubmoduleLinearMapEq46

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.AuxNs1340
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.aux_sym_4730.Ab
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509 aux_sym_7129)
open aux_sym_6671.aux_sym_2902 (aux_sym_6519)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (aux_iff_lem_523 aux_eq_lem_12982)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs457)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_5066)
open AuxNs1671 (sumDef_94)

theorem prime_ne_zero_lem_4 (lv : F.aux_sym_3085) (aux_sym_4680 : auxDef_12405) (cg : AuxNs1671.primeDef_188) (D : AuxStruct54) : ∃ c : ℕ, ∀ (G H : Type) [Group G] [Group H] (ρ : Bool → G →* D.aux_sym_5807 3) 𝒯,
    AuxStruct302 ρ 𝒯 → ∀ s ∈ 𝒯, ∀ (σ σ' : H →* D.aux_sym_5807 3) (A : Set H) y (B : ℝ) U N v x, 2 ≤ B → aux_sym_5701 B y → AuxStruct242 σ A B → AuxStruct242 σ' A B → D.aux_sym_5787 U (s false) →
    D.AuxNs244 U N v → Stab (aux_sym_4596 (s false) (s false)) (aux_decl_638 σ σ' A y) → AuxNs262 (ρ false) (ρ false) (aux_decl_638 σ σ' A y) → aux_sym_7990 (aux_decl_638 σ σ' A y) x →
    ad D.L ℝ (s false) *ᵥ x ≠ 0 → aux_sym_2857 𝒯 v (s false) ∨ ∃ (w : _) (m : ℕ), sumDef_94 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ z ∈ aux_decl_638 σ σ' A y, Commute (aux_sym_3555 l z) (aux_sym_3555 l w)) → l ∣ m := by
  obtain ⟨c₁, aux_sym_4680⟩ := aux_sym_4680 D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh h_step_1658 hn hp st aux_sym_1850 aux_sym_10091 ne => ?_⟩
  obtain ⟨b, n, w, -, hw, -, sp⟩ := aux_sym_4680 H σ σ' A y B hB hy sh h_step_1658
  obtain ⟨sub, e⟩ := aux_decl_33 hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (aux_le_lem_10351 hB _)) (fun i => aux_lem_804 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (aux_decl_24 lv F hs aux_sym_1850 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => aux_lem_11769 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (aux_mem_lem_1948 (sub ⟨i, rfl⟩))⟩)) aux_sym_10091 ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩

def primeDef_73 : Prop := submonoidDef_9 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.aux_sym_5787 U (s false) → D.AuxNs244 U N v → AuxStruct242 (ρ false) A B → ¬ aux_sym_2857 𝒯 v (s false) →
  (AuxStruct242 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → ∃ (w : _) (m : ℕ), sumDef_94 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (aux_sym_3555 l (ρ true γ * (ρ false γ)⁻¹).1.1) (aux_sym_3555 l w)) → l ∣ m) ∧
  ∀ T, aux_sym_5701 B (ρ false T).1.1 → ρ false T ≠ 1 → ∃ (w : _) (m : ℕ), sumDef_94 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (aux_sym_3555 l (ρ false (γ * T * γ⁻¹)).1.1) (aux_sym_3555 l w)) → l ∣ m
theorem aux_sym_10700 (lv : F.aux_sym_3085) (eq : aux_sym_2883) (un : auxDef_10752) (aux_sym_4680 : auxDef_12405) (cg : AuxNs1671.primeDef_188) : primeDef_73 := fun D => by
  obtain ⟨c, rr⟩ := prime_ne_zero_lem_4 lv aux_sym_4680 cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh aux_sym_6833 => ⟨fun h_step_1658 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := of_submonoid_lem_3 (ρ := ρ) gen
    have aux_sym_6682 : Stab (aux_sym_4596 b b) (auxDef_12358 ρ A) := mem_of_submodule_linear_map_lem_4 _ _ (aux_mem_lem_561
      (by rw [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => aux_sym_7454 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, aux_sym_1112, aux_sym_9946⟩ := (rr G _ ρ 𝒯 F s hs _ _ (aux_sym_10162 ρ A) 1 B U N v (s true - s false) hB (aux_lem_804 aux_lem_5066 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_1658 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => aux_eq_lem_12910 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (aux_sym_6682 y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (aux_mem_lem_1948 aux_mem_lem_1661)
        rwa [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, ← aux_sym_6328, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, aux_sym_6513, sub_zero] at k)).symm).resolve_left aux_sym_6833
    exact ⟨w, m, m0, m1, aux_sym_1112, fun l q hl => aux_sym_9946 l q (aux_mem_lem_1913 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : AuxNs262 (ρ false) (ρ false) (aux_decl_638 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => mem_of_submonoid_lem_4 (top γ)
    have aux_sym_4629 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have aux_sym_9323 : Stab (aux_sym_4596 (s false) (s false)) (aux_decl_638 (ρ false) (ρ false) A (ρ false T).1.1) := mem_of_submodule_linear_map_lem_4 _ _ fun z hz => by
      obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := F.split
      rw [← aux_eq_lem_12910 _ _ Z Z]
      refine add_mem (aux_sym_619 _ st s hs _ (aux_mem_lem_1948 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := aux_eq_lem_2100 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [aux_sym_7014] at this
      simp only [aux_sym_4629]
      rw [aux_eq_lem_13019, congrArg (· * aux_sym_7674 _) this, mul_assoc, aux_decl_375, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - aux_sym_47 (ρ false T).1 (s false)) hB hT sh sh hn hp aux_sym_9323 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left aux_sym_6833).imp fun w ⟨m, m0, m1, aux_sym_1112, aux_sym_9946⟩ =>
        ⟨m, m0, m1, aux_sym_1112, fun l q hl => aux_sym_9946 l q ?_⟩
    · have m' : Commute (aux_sym_7674 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ aux_sym_3010 z from h _ (aux_mem_lem_1948 aux_mem_lem_1661))
      have := (h _ (aux_sym_9323 _ (aux_mem_lem_1948 aux_mem_lem_1661))).mul_left m'
      rw [aux_eq_lem_13019, sub_mul, mul_assoc (ad D.L ℝ _), aux_sym_3, mul_one, ← aux_eq_lem_2100 lv, ← aux_sym_6328] at this
      exact this
    · rw [mulVec_sub, aux_sym_6513, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (aux_sym_122.aux_sym_7798 (aux_decl_416 lv _) hn.1)).1 k
      have aux_sym_9569 : ∀ k : ℕ, s false = aux_sym_47 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (aux_sym_122.aux_sym_324 _).symm
        | succ k ih => rw [pow_succ, aux_sym_122.aux_sym_10662, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (aux_sym_9569 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [aux_sym_4629] using hl γ

theorem aux_le_lem_6685 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_407 : auxDef_9569) (D : AuxStruct54) : ∃ c : ℕ, ∀ (𝒯 : Set (Bool → aux_sym_3583 D.n ℝ)) (B : ℝ), 2 ≤ B → ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯,
    ∀ U N v U' (N' : ℕ), auxDef_4041 D U (s false) → D.AuxNs244 U N v → aux_sym_2857 𝒯 v (s false) → auxDef_4041 D U' (τ false) → D.AuxNs313 U' N' → (N' : ℝ) ≤ B →
      D.aux_sym_5787 U' (s false) → aux_sym_270 D (s false) (B ^ c) := by
  obtain ⟨c, aux_sym_407⟩ := aux_sym_407 D
  refine ⟨2 * c, fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, aux_sym_5555, ne, aux_sym_5336, aux_sym_9236, aux_sym_9307, z⟩ ha' hd hN hn => ?_⟩
  have aux_sym_5420 : ∀ {U y}, D.aux_sym_5787 U y → D.aux_sym_7570 (aux_sym_6519 D U U) y := fun o => ⟨o.1, aux_lem_2648, aux_iff_lem_1866.2 o.2.2⟩
  have pf := ((aux_sym_5655 D V _).2 aux_sym_5555).2.1
  have m1 : V ≤ D.aux_decl_364 (s false) := aux_sym_5555.2 _ (aux_lem_32166 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    aux_iff_lem_1866.2 ((aux_iff_lem_339 p (aux_lem_4423 ha.1) _).1 (z a m))).trans (aux_decl_300 ha.1 ha.2))
  have o' := aux_lem_4423 ha'.1
  have m0 := (((aux_sym_5791 D U' _ o').2.1 _ (aux_lem_4423 (aux_sym_5420 o')) fun _ m => ⟨m.1, aux_sym_7129 (fun a q => aux_iff_lem_523.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (aux_decl_300 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (aux_sym_5420 hn).2.2 (aux_sym_5420 o').2.2⟩
  have aux_sym_1112 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have aux_sym_9946 : D.aux_decl_364 (τ false) ≤ aux_sym_6519 D W W := sInf_le (aux_sym_5420 (aux_sym_9307 τ hτ)).2
  obtain ⟨M, n1, aux_sym_6544⟩ := aux_sym_407 U' V _ N' hn aux_sym_5555.1 aux_sym_1112 (fun z q => aux_mem_lem_1698 pf le_rfl fun a h => aux_lem_28690 aux_sym_5555 (aux_sym_9307 s hs) aux_sym_5336 aux_sym_9236
    (aux_mem_lem_1698 pf aux_sym_5336 (fun a h => aux_sym_9946 (ha'.2 z q a (aux_sym_1112 h))) a h)) pf hd
  refine ⟨V, M, ne, aux_sym_5555, m1, aux_sym_6544, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end aux_sym_6671.aux_sym_4730.AuxNs1340
