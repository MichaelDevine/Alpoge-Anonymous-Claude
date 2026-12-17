module

public import Proofs.ZMod.ZmodNnrealFinset5
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs710

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs200.AuxNs319

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem zmod_eq_lem_160 {m n : ℕ} [NeZero n] (h : m = n) (a : ZMod n) : (((a.val : ZMod m)).val : ZMod n) = a := by
  subst h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem aux_eq_lem_8241 (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (i : σ₁) (l : Fin N) :
    aux_sym_10207.auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [aux_sym_10207.auxDef_9962, aux_sym_565]

omit [DecidableEq σ₁] [DecidableEq σ₀] in
theorem aux_lem_2804 (i : σ₁) : (Sum.inl i : σ₁ ⊕ σ₀) ∉ aux_sym_565 σ₁ σ₀ := by
  simp [aux_sym_565]

def auxDef_726 (N : ℕ) : σ₁ × Fin N ≃ {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ aux_sym_565 σ₁ σ₀} :=
  Equiv.ofBijective (fun k => ⟨(Sum.inl k.1, k.2), aux_lem_2804 k.1⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact Prod.ext h'.1 h'.2,
    fun k => by
      obtain ⟨⟨a, l⟩, h⟩ := k
      cases a with
      | inl i => exact ⟨(i, l), rfl⟩
      | inr j => exact absurd h (by simp [aux_sym_565])⟩

end aux_sym_10207.AuxNs200.AuxNs710
