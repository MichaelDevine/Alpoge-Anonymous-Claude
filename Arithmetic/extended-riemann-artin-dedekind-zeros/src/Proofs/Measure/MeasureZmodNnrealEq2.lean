module

public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs126

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

theorem zmod_finset_eq_lem_9 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] (i : σ) (s : Finset (ZMod n)) :
    (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card * n = s.card * Fintype.card (σ → ZMod n) := by
  have h1 : (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card =
      s.card * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.funSplitAt i (ZMod n)).subtypeEquiv (p := fun a => a i ∈ s)
        (q := fun p => p.1 ∈ s) (fun a => Iff.rfl)),
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => x ∈ s)), Fintype.card_prod]
    simp
  have h2 : Fintype.card (σ → ZMod n) = n * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ZMod n)), Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

theorem zmod_finset_le_lem_9 {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_coe] at hx
          have := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
          omega
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem eq_of_zmod_lem_296 {σ : Type} {Q aux_sym_4692 q₂ : ℕ} [NeZero Q] [NeZero aux_sym_4692] [NeZero q₂]
    (x : σ → ZMod Q) (a : σ → ZMod aux_sym_4692) (b : σ → ZMod q₂) (h : ∀ i, (a i).val + (b i).val < aux_sym_4692) :
    zmodDef_292 (zmodDef_292 x a) b = zmodDef_292 x (zmodDef_292 a b) := by
  funext i
  have hi := h i
  have hbv : (((b i).val : ℕ) : ZMod aux_sym_4692).val = (b i).val := ZMod.val_cast_of_lt (by omega)
  simp only [zmodDef_292]
  rw [ZMod.val_add, hbv, Nat.mod_eq_of_lt hi]
  push_cast
  ring

theorem finset_card_le_lem_76 {σ : Type} [Fintype σ] [DecidableEq σ] {Q aux_sym_4692 q₂ : ℕ} [NeZero Q] [NeZero aux_sym_4692] [NeZero q₂] {t : ℝ}
    (ht : (q₂ : ℝ) ≤ t * aux_sym_4692) :
    ((Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
        (aux_sym_5838.Box fun _ : σ => q₂) => zmodDef_292 (zmodDef_292 p.1 p.2.1) p.2.2 ≠ zmodDef_292 p.1 (zmodDef_292 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * t) * (Fintype.card (aux_sym_5838.Box fun _ : σ => Q) * Fintype.card (aux_sym_5838.Box fun _ : σ => aux_sym_4692) *
        Fintype.card (aux_sym_5838.Box fun _ : σ => q₂)) := by
  set aux_sym_9257 := Fintype.card (aux_sym_5838.Box fun _ : σ => Q)
  set aux_sym_9386 := Fintype.card (aux_sym_5838.Box fun _ : σ => aux_sym_4692)
  set N2 := Fintype.card (aux_sym_5838.Box fun _ : σ => q₂)
  have h_step_34015 : ∀ i : σ, (Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
      (aux_sym_5838.Box fun _ : σ => q₂) => aux_sym_4692 ≤ (p.2.1 i).val + (p.2.2 i).val).card * aux_sym_4692 ≤ q₂ * (aux_sym_9257 * aux_sym_9386 * N2) := by
    intro i
    have hinner : ∀ b : aux_sym_5838.Box fun _ : σ => q₂,
        (Finset.univ.filter fun a : aux_sym_5838.Box (fun _ : σ => aux_sym_4692) => aux_sym_4692 ≤ (a i).val + (b i).val).card * aux_sym_4692 ≤
          q₂ * aux_sym_9386 := by
      intro b
      have hs := zmod_finset_le_lem_9 (n := aux_sym_4692) (b i).val
      have hb : (b i).val < q₂ := ZMod.val_lt _
      have h1 := zmod_finset_eq_lem_9 (σ := σ) (n := aux_sym_4692) i (Finset.univ.filter fun x : ZMod aux_sym_4692 => aux_sym_4692 ≤ x.val + (b i).val)
      have heq : (Finset.univ.filter fun a : aux_sym_5838.Box (fun _ : σ => aux_sym_4692) => aux_sym_4692 ≤ (a i).val + (b i).val) =
          Finset.univ.filter fun a : σ → ZMod aux_sym_4692 =>
            a i ∈ Finset.univ.filter fun x : ZMod aux_sym_4692 => aux_sym_4692 ≤ x.val + (b i).val := by
        ext a
        simp
      rw [heq, h1]
      exact Nat.mul_le_mul_right _ (hs.trans hb.le)
    have aux_sym_8200 : (Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
        (aux_sym_5838.Box fun _ : σ => q₂) => aux_sym_4692 ≤ (p.2.1 i).val + (p.2.2 i).val) =
        (Finset.univ : Finset (aux_sym_5838.Box fun _ : σ => Q)) ×ˢ
          (Finset.univ.filter fun r : (aux_sym_5838.Box fun _ : σ => aux_sym_4692) × (aux_sym_5838.Box fun _ : σ => q₂) =>
            aux_sym_4692 ≤ (r.1 i).val + (r.2 i).val) := by
      ext p
      simp
    have hsum : (Finset.univ.filter fun r : (aux_sym_5838.Box fun _ : σ => aux_sym_4692) × (aux_sym_5838.Box fun _ : σ => q₂) =>
        aux_sym_4692 ≤ (r.1 i).val + (r.2 i).val).card =
        ∑ b : aux_sym_5838.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : aux_sym_5838.Box (fun _ : σ => aux_sym_4692) => aux_sym_4692 ≤ (a i).val + (b i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    rw [aux_sym_8200, Finset.card_product, Finset.card_univ, hsum, mul_assoc, Finset.sum_mul]
    calc aux_sym_9257 * ∑ b : aux_sym_5838.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : aux_sym_5838.Box (fun _ : σ => aux_sym_4692) => aux_sym_4692 ≤ (a i).val + (b i).val).card * aux_sym_4692 ≤
        aux_sym_9257 * ∑ _b : aux_sym_5838.Box (fun _ : σ => q₂), q₂ * aux_sym_9386 :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hinner b)
      _ = q₂ * (aux_sym_9257 * aux_sym_9386 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
  have hsub : (Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
      (aux_sym_5838.Box fun _ : σ => q₂) => zmodDef_292 (zmodDef_292 p.1 p.2.1) p.2.2 ≠ zmodDef_292 p.1 (zmodDef_292 p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun i : σ => Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) ×
        (aux_sym_5838.Box fun _ : σ => aux_sym_4692) × (aux_sym_5838.Box fun _ : σ => q₂) => aux_sym_4692 ≤ (p.2.1 i).val + (p.2.2 i).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    exact hp (eq_of_zmod_lem_296 p.1 p.2.1 p.2.2 aux_sym_8036)
  have h_step_49821 : (0 : ℝ) < aux_sym_4692 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_4692)
  have hN : (0 : ℝ) ≤ (aux_sym_9257 * aux_sym_9386 * N2 : ℕ) := Nat.cast_nonneg _
  have hWr : ∀ i : σ, ((Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
      (aux_sym_5838.Box fun _ : σ => q₂) => aux_sym_4692 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℝ) ≤
        t * (aux_sym_9257 * aux_sym_9386 * N2 : ℕ) := by
    intro i
    have h := h_step_34015 i
    have hr : (((Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
        (aux_sym_5838.Box fun _ : σ => q₂) => aux_sym_4692 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) * aux_sym_4692 ≤
          (q₂ : ℝ) * (aux_sym_9257 * aux_sym_9386 * N2 : ℕ) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ h_step_49821
    calc _ ≤ (q₂ : ℝ) * (aux_sym_9257 * aux_sym_9386 * N2 : ℕ) := hr
      _ ≤ (t * aux_sym_4692) * (aux_sym_9257 * aux_sym_9386 * N2 : ℕ) := mul_le_mul_of_nonneg_right ht hN
      _ = t * (aux_sym_9257 * aux_sym_9386 * N2 : ℕ) * aux_sym_4692 := by ring
  calc ((Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
        (aux_sym_5838.Box fun _ : σ => q₂) => zmodDef_292 (zmodDef_292 p.1 p.2.1) p.2.2 ≠ zmodDef_292 p.1 (zmodDef_292 p.2.1 p.2.2)).card : ℝ)
      ≤ ((∑ i : σ, (Finset.univ.filter fun p : (aux_sym_5838.Box fun _ : σ => Q) × (aux_sym_5838.Box fun _ : σ => aux_sym_4692) ×
          (aux_sym_5838.Box fun _ : σ => q₂) => aux_sym_4692 ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : σ, t * (aux_sym_9257 * aux_sym_9386 * N2 : ℕ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => by exact_mod_cast hWr i
    _ = (Fintype.card σ * t) * (aux_sym_9257 * aux_sym_9386 * N2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end aux_sym_10207.AuxNs200.MeasureZmodNs126
