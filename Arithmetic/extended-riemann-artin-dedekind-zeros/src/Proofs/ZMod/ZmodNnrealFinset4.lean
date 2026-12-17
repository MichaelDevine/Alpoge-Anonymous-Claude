module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797.ZmodNnrealNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

abbrev auxDef_6487 (σ : Type) (q q₂ q₁ q₁' q₃ : ℕ) : Type :=
  ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) ×
    ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) × (Box fun _ : σ => q₃)

theorem zmod_eq_lem_232 {n m : ℕ} (x : ZMod n) (hm : m < n) (h : x.val + m < n) :
    (x + (m : ZMod n)).val = x.val + m := by
  have hc : ((m : ZMod n)).val = m := ZMod.val_cast_of_lt hm
  rw [ZMod.val_add_of_lt (by rw [hc]; exact h), hc]

theorem aux_le_lem_1382 {σ : Type} {q q₂ q₁ q₁' q₃ : ℕ} [NeZero q] [NeZero q₂] [NeZero q₁] [NeZero q₁'] [NeZero q₃]
    (h : q₃ ≤ q₁') (p : auxDef_6487 σ q q₂ q₁ q₁' q₃)
    (hp : aux_sym_7357.zmodDef_226 (auxDef_7392 p.1 p.2.2) p.2.1 ≠ aux_sym_7357.zmodDef_226 p.1 (p.2.1.1, zmodDef_292 p.2.1.2 p.2.2)) :
    ∃ α, q₁' ≤ (p.2.1.2 α).val + (p.2.2 α).val := by
  obtain ⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩ := p
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  apply hp
  refine Prod.ext rfl (funext fun α => ?_)
  have h_step_45747 : (c α).val < q₁' := lt_of_lt_of_le (ZMod.val_lt (c α : ZMod q₃)) h
  have key : ((d₂ α : ZMod q₁') + (((c α).val : ℕ) : ZMod q₁')).val = (d₂ α).val + (c α).val :=
    zmod_eq_lem_232 (d₂ α : ZMod q₁') h_step_45747 (aux_sym_8036 α)
  simp only [aux_sym_7357.zmodDef_226, auxDef_7392, zmodDef_292] at key ⊢
  rw [key, Nat.cast_add]
  ring

def finsetDef_418 {σ : Type} [Fintype σ] [DecidableEq σ] (q q₂ q₁ q₁' q₃ : ℕ) [NeZero q] [NeZero q₂] [NeZero q₁] [NeZero q₁'] [NeZero q₃]
    (α : σ) : Finset (auxDef_6487 σ q q₂ q₁ q₁' q₃) :=
  Finset.univ.filter fun p => q₁' ≤ (p.2.1.2 α).val + (p.2.2 α).val

theorem card_le_lem_372 {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ q₁ q₁' q₃ : ℕ} [NeZero q] [NeZero q₂]
    [NeZero q₁] [NeZero q₁'] [NeZero q₃] (α : σ) :
    (finsetDef_418 q q₂ q₁ q₁' q₃ α).card * q₁' ≤ Fintype.card (auxDef_6487 σ q q₂ q₁ q₁' q₃) * q₃ := by
  let f : auxDef_6487 σ q q₂ q₁ q₁' q₃ × ZMod q₁' → auxDef_6487 σ q q₂ q₁ q₁' q₃ × ℕ := fun x =>
    ((x.1.1, (x.1.2.1.1, Function.update x.1.2.1.2 α ((x.1.2.1.2 α : ZMod q₁') + x.2)), x.1.2.2),
      (x.1.2.1.2 α : ZMod q₁').val + (x.1.2.2 α : ZMod q₃).val - q₁')
  have hle := Finset.card_le_card_of_injOn
    (s := finsetDef_418 q q₂ q₁ q₁' q₃ α ×ˢ (Finset.univ : Finset (ZMod q₁')))
    (t := (Finset.univ : Finset (auxDef_6487 σ q q₂ q₁ q₁' q₃)) ×ˢ Finset.range q₃) f ?_ ?_
  · simp only [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_range] at hle
    exact hle
  · intro x hx
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩, k⟩ := x
    have hx' : q₁' ≤ (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val := by
      simpa [finsetDef_418] using hx
    have h1 : (d₂ α : ZMod q₁').val < q₁' := ZMod.val_lt _
    have h2 : (c α : ZMod q₃).val < q₃ := ZMod.val_lt _
    have h3 : (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' < q₃ := by omega
    simpa [f] using h3
  · intro x hx y hy hxy
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩, k⟩ := x
    obtain ⟨⟨⟨a₁', a₂'⟩, ⟨d₁', d₂'⟩, c'⟩, k'⟩ := y
    have hx' : q₁' ≤ (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val := by
      simpa [finsetDef_418] using hx
    have hy' : q₁' ≤ (d₂' α : ZMod q₁').val + (c' α : ZMod q₃).val := by
      simpa [finsetDef_418] using hy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, hu⟩, rfl⟩, hn⟩ := hxy
    have hn' : (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' =
        (d₂' α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' := hn
    have aux_sym_6589 : (d₂ α : ZMod q₁') = d₂' α := ZMod.val_injective _ (by omega)
    have hk : k = k' := by
      have hα := congrFun hu α
      simp only [Function.update_self] at hα
      rw [aux_sym_6589] at hα
      exact add_left_cancel hα
    have hd : d₂ = d₂' := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        exact aux_sym_6589
      · have hβ' := congrFun hu β
        simp only [Function.update_of_ne hβ] at hβ'
        exact hβ'
    subst hd hk
    rfl

theorem finset_card_le_lem_15 {σ : Type} [Fintype σ] [DecidableEq σ] (q q₂ q₁ q₁' q₃ : ℕ) [NeZero q] [NeZero q₂] [NeZero q₁]
    [NeZero q₁'] [NeZero q₃] (h : q₃ ≤ q₁') :
    ((Finset.univ.filter fun p : ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) ×
        ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) × (Box fun _ : σ => q₃) =>
        aux_sym_7357.zmodDef_226 (auxDef_7392 p.1 p.2.2) p.2.1 ≠ aux_sym_7357.zmodDef_226 p.1 (p.2.1.1, zmodDef_292 p.2.1.2 p.2.2)).card : ℝ) ≤
      ((Fintype.card σ : ℝ) * q₃ / q₁') *
        (Fintype.card ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) *
          Fintype.card ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) * Fintype.card (Box fun _ : σ => q₃)) := by
  have hq : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (NeZero.pos q₁')
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
    (t := Finset.univ.biUnion fun α : σ => finsetDef_418 q q₂ q₁ q₁' q₃ α) ?_)) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨α, hα⟩ := aux_le_lem_1382 h p hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, finsetDef_418, Finset.mem_filter]
    exact ⟨α, hα⟩
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  have hα : ∀ α : σ, ((finsetDef_418 q q₂ q₁ q₁' q₃ α).card : ℝ) ≤
      Fintype.card (auxDef_6487 σ q q₂ q₁ q₁' q₃) * q₃ / q₁' := by
    intro α
    rw [le_div_iff₀ hq]
    exact_mod_cast card_le_lem_372 α
  push_cast
  refine le_trans (Finset.sum_le_sum fun α _ => hα α) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [auxDef_6487, Fintype.card_prod, Nat.cast_mul]
  ring

end aux_sym_10207.AuxNs259.aux_sym_6797.ZmodNnrealNs2
