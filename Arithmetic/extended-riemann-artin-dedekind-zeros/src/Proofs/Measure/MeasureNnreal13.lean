module
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {m : ℕ}

def auxDef_5352 (m s : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // (α.2 : ℕ) ≠ s ∧ (α.2 : ℕ) ≠ s + 1}

def auxDef_9629 (m s : ℕ) (hs : s < m) (Λ : Type) [DecidableEq Λ] : aux_sym_6449 Λ (auxDef_5352 m s Λ) (Λ × Fin (m + 1)) where
  toFun := fun x => match x with
    | Sum.inl (ℓ, i) => (ℓ, if i = 0 then ⟨s + 1, by omega⟩ else ⟨s, by omega⟩)
    | Sum.inr a => a.1
  invFun := fun α =>
    if h1 : (α.2 : ℕ) = s + 1 then Sum.inl (α.1, 0)
    else if h0 : (α.2 : ℕ) = s then Sum.inl (α.1, 1) else Sum.inr ⟨α, h0, h1⟩
  left_inv := by
    intro x
    rcases x with ⟨ℓ, i⟩ | ⟨α, h0, h1⟩
    · fin_cases i <;> simp
    · simp [h0, h1]
  right_inv := by
    intro α
    obtain ⟨ℓ, i⟩ := α
    by_cases h1 : (i : ℕ) = s + 1
    · simp only [h1, dite_true]
      simp [Fin.ext_iff, h1]
    · by_cases h0 : (i : ℕ) = s
      · simp [h1, h0, Fin.ext_iff]
      · simp [h1, h0]

def auxDef_1222 (e : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  Function.update (Function.update e (s + 1) (e (s + 1) + 1)) s (e s - 1)

theorem aux_eq_lem_802 (s : ℕ) (hs : s < m) (ℓ : Λ) :
    (auxDef_9629 m s hs Λ).up ℓ = (ℓ, ⟨s + 1, by omega⟩) ∧ (auxDef_9629 m s hs Λ).lo ℓ = (ℓ, ⟨s, by omega⟩) := by
  constructor
  · first
      | rfl
      | simp [aux_sym_6449.up, auxDef_9629]
  · first
      | rfl
      | simp [aux_sym_6449.lo, auxDef_9629]

theorem aux_eq_lem_7860 (s : ℕ) (hs : s < m) {e : ℕ → ℕ} (he : 1 ≤ e s) :
    (auxDef_9629 m s hs Λ).AuxNs1035 2 (aux_sym_7643 m e) ∧
      (auxDef_9629 m s hs Λ).aux_sym_4055 2 (aux_sym_7643 m e) = aux_sym_7643 m (auxDef_1222 e s) := by
  obtain ⟨k, hk⟩ : ∃ k, e s = k + 1 := ⟨e s - 1, by omega⟩
  refine ⟨⟨by norm_num, fun π => ?_⟩, ?_⟩
  · rw [(aux_eq_lem_802 (Λ := Λ) s hs π).2]
    show 2 ∣ 2 ^ e s
    rw [hk, pow_succ]
    exact dvd_mul_left 2 _
  · funext α
    obtain ⟨ℓ, i⟩ := α
    have hsymm : (auxDef_9629 m s hs Λ).symm (ℓ, i) =
        if h1 : (i : ℕ) = s + 1 then Sum.inl (ℓ, 0)
        else if h0 : (i : ℕ) = s then Sum.inl (ℓ, 1) else Sum.inr ⟨(ℓ, i), h0, h1⟩ := rfl
    by_cases h1 : (i : ℕ) = s + 1
    · have aux_sym_8036 : s + 1 ≠ s := by omega
      simp only [aux_sym_6449.aux_sym_4055, hsymm, h1, dite_true, aux_sym_7643, auxDef_1222, Function.update_apply, aux_sym_8036,
        if_false, if_true]
      rw [pow_succ, mul_comm]
    · by_cases h0 : (i : ℕ) = s
      · simp only [aux_sym_6449.aux_sym_4055, hsymm, h1, h0, dite_true, dite_false, aux_sym_7643, auxDef_1222,
          Function.update_apply, if_true]
        rw [hk, pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
        simp
      · simp only [aux_sym_6449.aux_sym_4055, hsymm, h1, h0, dite_false, aux_sym_7643, auxDef_1222, Function.update_apply,
          if_false]

theorem aux_lem_28537 (s : ℕ) (hs : s < m) (f : Λ → ℤ → ℕ) (ℓ : Λ) (k : ℤ) :
    let g : Λ × Fin (m + 1) → ℤ → ℕ := fun α k => f α.1 k + α.2 - m
    g ((auxDef_9629 m s hs Λ).lo ℓ) k ≤ g ((auxDef_9629 m s hs Λ).up ℓ) k ∧
      g ((auxDef_9629 m s hs Λ).up ℓ) k ≤ g ((auxDef_9629 m s hs Λ).lo ℓ) k + 1 := by
  intro g
  obtain ⟨hu, hl⟩ := aux_eq_lem_802 (Λ := Λ) s hs ℓ
  simp only [g, hu, hl, Fin.val_mk]
  constructor <;> omega

end aux_sym_10207.AuxNs5455
