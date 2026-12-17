import Proofs.NumberField.NumberFieldPlaceMvpoly38
import Proofs.General.Card

namespace aux_sym_5167.AuxNs1036
open Fintype (card)

namespace AuxNs5585

private def aux_sym_3699 {s r W : ℕ} (c : AuxNs2894.AuxNs4230 s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem aux_lem_28258 {s r W : ℕ} (κ : AuxNs38 (Fin s ⊕ Fin r)) (hκ : κ.auxDef_3529 W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : AuxNs2894.AuxNs4230 s r W, c.aux_sym_16 = κ ∧ aux_sym_3699 c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have aux_sym_4200 : AuxNs2894.AuxNs4230.aux_sym_203
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : AuxNs2894.AuxNs4230 s r W) = κ.e := by
      funext l
      simp only [AuxNs2894.AuxNs4230.aux_sym_203]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [AuxNs2894.AuxNs4230.aux_sym_16, AuxNs2894.AuxNs4230.kind, aux_sym_4200]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [aux_sym_3699]

end AuxNs5585

theorem aux_lem_14770 : AuxNs5585 := by
  intro s r K W hs hK hW
  refine ⟨AuxNs2894.AuxNs4230 s r W, inferInstance, AuxNs2894.AuxNs4230.aux_sym_16,
    AuxNs5585.aux_sym_3699, AuxNs2894.card_le_lem_187 hs hK hW,
    AuxNs2894.AuxNs4230.aux_lem_32870, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := AuxNs5585.aux_lem_28258 κ hκ τ
  exact ⟨c, hc, hτ⟩

end aux_sym_5167.AuxNs1036
