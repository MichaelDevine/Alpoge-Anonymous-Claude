import Proofs.Matrix.MatrixDetComplex66
import Proofs.Matrix.MatrixSubmoduleLinearMap80

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.Ab
open aux_sym_4729.H aux_sym_4729.H.G
open aux_sym_4729.K (Sc aux_sym_2733 aux_sym_5)
variable {s : Sc} {D : AuxStruct54} {c c₁ c₂ i j : ℕ}
open Matrix aux_sym_6671.AuxStruct54 aux_sym_6671.H
open aux_sym_6671.L hiding aux_sym_324 aux_sym_10662
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509 aux_sym_10662 aux_sym_324 aux_sym_7129)
open aux_sym_6671.aux_sym_2902 (aux_sym_6519)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (aux_iff_lem_523 aux_eq_lem_12982)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs457)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_5066)
theorem aux_le_lem_6699 (aux_sym_4680 : auxDef_9814 D c₁) (cg : auxDef_12065 D c₂) : ∀ (G : Type) [Group G] (σ σ' : G →* D.aux_sym_5807 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → aux_sym_5701 B y → AuxStruct242 σ A B → AuxStruct242 σ' A B → D.aux_sym_5787 U τ → D.AuxNs244 U N v → (N : ℝ) ≤ B → Stab (aux_sym_4596 τ τ) (aux_decl_638 σ σ' A y) →
      (∀ z ∈ submoduleDef_133 (aux_decl_638 σ σ' A y), Commute z (aux_sym_7674 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ ((c₁ * (c₁ + 1) + 1) * c₂) ∧ ∀ l, (∀ z ∈ aux_decl_638 σ σ' A y, Commute (aux_sym_3555 l z) (aux_sym_3555 l v)) → l ∣ m := by
  intro G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aux_sym_4680 G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := aux_decl_33 hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (aux_le_lem_10351 hB _))
    (hN.trans (aux_le_lem_10351 hB _)) (fun i => aux_lem_804 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem aux_lem_23887 (lv : F.aux_sym_3085) (eq : aux_sym_2883) (un : auxDef_10752) (aux_sym_4680 : auxDef_9814 D c₁) (cg : auxDef_12065 D c₂) : auxDef_2323 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  have rr := aux_le_lem_6699 aux_sym_4680 cg
  generalize (c₁ * (c₁ + 1) + 1) * c₂ = c at rr ⊢
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun h_step_1658 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := of_submonoid_lem_3 (ρ := ρ) gen
    have aux_sym_6682 : Stab (aux_sym_4596 b b) (auxDef_12358 ρ A) := mem_of_submodule_linear_map_lem_4 _ _ (aux_mem_lem_561
      (by rw [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => aux_sym_7454 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (aux_sym_10162 ρ A) 1 B U _ N v hB (aux_lem_804 aux_lem_5066 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_1658 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => aux_eq_lem_12910 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (aux_sym_6682 y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, aux_sym_6513, sub_zero] at k)).symm⟩) fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l v' hl => aux_sym_9946 l (aux_mem_lem_1913 hl)⟩
    rw [aux_eq_lem_2100 lv]
    refine aux_mem_lem_2444 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (aux_mem_lem_1948 aux_mem_lem_1661)
    rwa [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, ← aux_sym_6328, sub_sub_sub_cancel_right] at this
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
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN aux_sym_9323).imp (fun h => ⟨s false - aux_sym_47 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l hl => aux_sym_9946 l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ aux_sym_3010 (aux_sym_7674 v) := h _ (aux_mem_lem_1948 ⟨γ, top γ, rfl⟩)
      have m' : Commute (aux_sym_7674 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (aux_sym_7674 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (aux_mem_lem_2444 (st γ) _ (aux_sym_9323 _ (aux_mem_lem_1948 aux_mem_lem_1661)))).mul_left m'
      rw [aux_eq_lem_1406, aux_eq_lem_1406, aux_eq_lem_13019, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (aux_sym_7674 (ρ false γ).1.1), aux_decl_375, mul_one,
        mul_assoc (aux_sym_7674 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), aux_sym_3, mul_one, ← aux_eq_lem_2100 lv, ← aux_sym_6328, ← aux_eq_lem_2100 lv] at this
      exact this
    · rw [mulVec_sub, aux_sym_6513, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (aux_sym_122.aux_sym_7798 (aux_decl_416 lv _) hn.1)).1 k
      have aux_sym_9569 : ∀ k : ℕ, s false = aux_sym_47 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (aux_sym_324 _).symm
        | succ k ih => rw [pow_succ, aux_sym_10662, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (aux_sym_9569 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [aux_sym_4629] using hl γ
theorem aux_lem_3543 (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_407 : auxDef_10006 D c) : auxDef_7555 D (2 * c) := by
  refine fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, aux_sym_9368, aux_sym_9616⟩ ha' hd hN hn => ?_
  have aux_sym_5420 : ∀ {U y}, D.aux_sym_5787 U y → D.aux_sym_7570 (aux_sym_6519 D U U) y := fun o => ⟨o.1, aux_lem_2648, aux_iff_lem_1866.2 o.2.2⟩
  obtain ⟨W, le, mem, aux_sym_9307⟩ := aux_sym_216 lv F hs (aux_sym_5420 (aux_lem_4423 ha.1))
  obtain ⟨V, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (aux_sym_5655 D W _).1 (aux_sym_9307 s hs)
  have pf := ((aux_sym_5655 D V _).2 aux_sym_5555).2.1
  have aux_sym_9236 : aux_sym_4713 W ⊓ D.pp (s false) ≤ aux_sym_4713 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_7129 aux_sym_5336)) (by
    rw [finrank_eq_lem_40 (aux_sym_9307 s hs), finrank_eq_lem_40 aux_sym_5555.1]
    exact Nat.mul_le_mul_left 2 ((aux_sym_5791 D W _ (aux_sym_9307 s hs)).2.1 V aux_sym_5555.1 aux_sym_3657.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.aux_decl_364 (s false) := aux_sym_5555.2 _ (aux_lem_32166 hn.1).2.1 ((inf_le_inf_right _ (aux_sym_7129 (aux_sym_5336.trans le))).trans (aux_decl_300 ha.1 ha.2))
  have o' := aux_lem_4423 ha'.1
  have m0 := (((aux_sym_5791 D U' _ o').2.1 _ (aux_lem_4423 (aux_sym_5420 o')) fun _ m => ⟨m.1, aux_sym_7129 (fun a q => aux_iff_lem_523.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (aux_decl_300 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (aux_sym_5420 hn).2.2 (aux_sym_5420 o').2.2⟩
  have aux_sym_1112 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have aux_sym_9946 : D.aux_decl_364 (τ false) ≤ aux_sym_6519 D W W := sInf_le (aux_sym_5420 (aux_sym_9307 τ hτ)).2
  obtain ⟨M, n1, aux_sym_6544⟩ := aux_sym_407 U' V _ N' hn aux_sym_5555.1 aux_sym_1112 (fun z q => aux_mem_lem_1698 pf le_rfl fun a h => aux_lem_28690 aux_sym_5555 (aux_sym_9307 s hs) aux_sym_5336 aux_sym_9236
    (aux_mem_lem_1698 pf aux_sym_5336 (fun a h => aux_sym_9946 (ha'.2 z q a (aux_sym_1112 h))) a h)) pf hd
  refine ⟨V, M, fun h0 => aux_sym_9616 ?_, aux_sym_5555, m1, aux_sym_6544, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (aux_lem_31391 (U := V) (W := ⊥)).2 (fun w k => ?_) (aux_sym_9236 ⟨aux_sym_122.aux_mem_lem_2277 (aux_sym_9307 s hs) (mem x fun γ =>
      aux_iff_lem_1866.2 ((aux_iff_lem_339 p (aux_lem_4423 ha.1) _).1 (aux_sym_9368 γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end aux_sym_6671.aux_sym_4730.Ab
