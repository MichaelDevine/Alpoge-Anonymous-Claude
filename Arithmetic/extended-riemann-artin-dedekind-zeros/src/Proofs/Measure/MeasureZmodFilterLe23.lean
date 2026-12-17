module
public import Proofs.Measure.MeasureZmodFilter22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.MeasureZmodNs8

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Filter aux_sym_10207.AuxNs77

private theorem card_lem_12 {n : ℕ} [NeZero n] (a : ZMod n) (w : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card ≤ w := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · intro c hc
      simpa using hc
    · intro b hb
      simpa using hb
    · intro c _
      simp
    · intro b _
      simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card
      ≤ (Finset.Ico (n - w) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ w := by
        rw [Nat.card_Ico]
        omega

private theorem finset_card_le_of_zmod_lem_7 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (aux_sym_6589 : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      simp
    · intro x _
      simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, aux_sym_6589]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_lem_12 (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem of_zmod_finset_lem_6 {κ m k N aux_sym_10933 N₁ : ℕ} [NeZero aux_sym_10933] (𝓔 : Finset (AuxStruct196 κ m → ℤ))
    (h_step_31778 : Finset (AuxStruct196 κ k → ℤ)) (x : aux_sym_8954 𝓔 N) (γ : aux_sym_8954 h_step_31778 aux_sym_10933) (D : AuxStruct196 κ k → ZMod N₁)
    (h : ∀ β, (γ.2 β).val + (D β).val < aux_sym_10933) :
    zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 (auxDef_4222 (k := k) 𝓔 N x D) γ =
      zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 x (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := N₁) γ D) := by
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [zmodFinsetDef_29, auxDef_4222, zmodFinsetDef_5, zmodDef_292, auxDef_4143, finsetDef_400]
  split_ifs with hα
  · have hβ := h (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)
    have aux_sym_6589 : (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩) +
        ((D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val : ZMod aux_sym_10933)).val =
        (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val + (D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hβ),
        Nat.mod_eq_of_lt hβ]
    rw [aux_sym_6589]
    push_cast
    ring
  · simp

open Classical in
theorem zmod_finset_le_lem_7 {κ m k N aux_sym_10933 N₁ : ℕ} [NeZero N] [NeZero aux_sym_10933] [NeZero N₁] (𝓔 : Finset (AuxStruct196 κ m → ℤ))
    (h_step_31778 : Finset (AuxStruct196 κ k → ℤ)) {τ : ℝ} (hτ : ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * aux_sym_10933) :
    ((Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁) =>
        zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 (auxDef_4222 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 p.1 (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (aux_sym_8954 𝓔 N) * Fintype.card (aux_sym_8954 h_step_31778 aux_sym_10933) * Fintype.card (AuxStruct196 κ k → ZMod N₁)) := by
  have h_step_35146 : (0 : ℝ) < aux_sym_10933 := Nat.cast_pos.mpr (NeZero.pos aux_sym_10933)
  let S : AuxStruct196 κ k → Finset (aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => aux_sym_10933 ≤ (p.2.1.2 β).val + (p.2.2 β).val
  have hS : ∀ β, aux_sym_10933 * (S β).card ≤ N₁ * Fintype.card (aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁)) :=
    fun β => finset_card_le_of_zmod_lem_7
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Pi.single β c : AuxStruct196 κ k → ZMod aux_sym_10933)))
        (Equiv.refl _)))
      (fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁) => p.2.1.2 β)
      (fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁) => (p.2.2 β).val) N₁ (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have h_step_53277 : Fintype.card (AuxStruct196 κ k) = κ * (k + 1) := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) * Fintype.card (aux_sym_8954 h_step_31778 aux_sym_10933) * Fintype.card (AuxStruct196 κ k → ZMod N₁) =
      (Fintype.card (aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁)) : ℝ) := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hP]
  have hsum : aux_sym_10933 * ∑ β, (S β).card ≤
      κ * (k + 1) * N₁ * Fintype.card (aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, aux_sym_10933 * (S β).card
        ≤ ∑ _β : AuxStruct196 κ k, N₁ * Fintype.card (aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, h_step_53277, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁) =>
        zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 (auxDef_4222 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 p.1 (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := N₁) p.2.1 p.2.2)).card ≤ ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra aux_sym_8036
    simp only [not_exists, not_le] at aux_sym_8036
    exact hp (of_zmod_finset_lem_6 𝓔 h_step_31778 p.1 p.2.1 p.2.2 aux_sym_8036)
  have h_step_7688 : (aux_sym_10933 : ℝ) * ((Finset.univ.filter fun p : aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁) =>
        zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 (auxDef_4222 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 p.1 (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      ((κ * (k + 1) * N₁ : ℕ) : ℝ) * Fintype.card (aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left aux_sym_10933 hcard).trans hsum
  have h_step_27790 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (aux_sym_8954 𝓔 N × aux_sym_8954 h_step_31778 aux_sym_10933 × (AuxStruct196 κ k → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ h_step_35146
  calc _ ≤ _ := h_step_7688
    _ ≤ _ := h_step_27790
    _ = _ := by ring

end aux_sym_10207.AuxNs77.MeasureZmodNs8
