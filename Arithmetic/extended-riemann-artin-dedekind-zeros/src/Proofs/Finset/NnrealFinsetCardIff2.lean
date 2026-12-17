module

public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.Finset.NnrealFinsetCard17
public import Proofs.General.Nnreal36
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Finset.NnrealFinsetCardEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.NnrealFinsetNs9

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs386 aux_sym_10207.AuxNs200.AuxNs5531

open Classical

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem finset_card_iff_lem {p : ℕ → Prop} [DecidablePred p] {r : ℕ} (hp : ∀ a b, a ≤ b → p b → p a)
    (hr : ∀ ν, r ≤ ν → ¬ p ν) (ν : ℕ) : p ν ↔ ν < ((Finset.range r).filter p).card := by
  have hex : ∃ m, ¬ p m := ⟨r, hr r le_rfl⟩
  obtain ⟨m, key, h_step_37784⟩ : ∃ m, (∀ n, p n ↔ n < m) ∧ m ≤ r := by
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hn => not_not.mp (Nat.find_min hex hn)⟩,
      Nat.find_min' hex (hr r le_rfl)⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_spec hex (hp _ _ hlt hn)
  have hS : (Finset.range r).filter p = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [hS, Finset.card_range, key]

theorem aux_lem_6898 {h₀ : ℕ} (hN : aux_sym_25 h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (aux_sym_637 β r + 1))
    (lv : Fin (2 ^ h₀)) :
    nnrealDef_14 h₀ (auxDef_13411 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      aux_sym_2427.aux_decl_583 (fun k => nnrealFinsetCardDef_2 η β r h₀ (l, lv) k - i) := by
  have hl : (l : ℕ) ≤ aux_sym_637 β r := Nat.lt_succ_iff.mp l.isLt
  have h_step_6258 := aux_lem_16824 hN hl
  rw [aux_eq_lem_8054 hN.h_pos] at h_step_6258
  funext j k
  have key := finset_card_iff_lem
    (p := fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η β r (l : ℕ) ν k) (r := r)
    (fun a b hab hb => le_trans hb (mul_le_mul_of_nonneg_left (h_step_6258.1 k hab) zero_le))
    (fun ν hν hp => by
      have h0 := h_step_6258.2.2.1 ν k hν
      simp only [h0, mul_zero, nonpos_iff_eq_zero] at hp
      exact (by positivity : ((lv : ℕ) : ℝ≥0) + 1 ≠ 0) hp)
    ((i : ℕ) + j)
  have hd : nnrealFinsetCardDef_2 η β r h₀ (l, lv) k =
      ((Finset.range r).filter fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η β r (l : ℕ) ν k).card := by
    unfold nnrealFinsetCardDef_2
    congr 1
  have e : (((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * aux_sym_8100 1 η β r (l : ℕ) ((i : ℕ) + j) k) ↔
      j < nnrealFinsetCardDef_2 η β r h₀ (l, lv) k - i := by
    rw [hd]
    exact key.trans (by omega)
  rw [← aux_eq_lem_8054 hN.h_pos] at e
  simp only [nnrealDef_14, auxDef_13411, aux_sym_2427.aux_decl_583]
  exact if_congr e rfl rfl

end aux_sym_10207.AuxNs200.AuxNs1625.NnrealFinsetNs9
