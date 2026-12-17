import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module
open scoped NNReal Classical

private theorem aux_sym_290 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (cl : AuxNs2638)
    (P : aux_sym_9762 k F) : P.val 0 = 0 := (P.aux_iff_lem_8 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aux_ne_zero_lem_585 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    {P : aux_sym_9762 k F} {a : F} (h : P.aux_sym_61 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.aux_sym_210

theorem aux_lem_22533 : auxDef_14118 := by
  intro cl hI hP hL hR hK hE hIn aux_sym_1499 hPl aux_sym_10283 L Ω F _ _ _ _ _ b hb _ X B ⟨π₀, h₀⟩ aux_sym_5212
  obtain ⟨p, hp⟩ := hE L Ω b hb B
  have hx : ∀ c, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have list : ∀ z : F, (∀ c, z ≠ algebraMap Ω F c) →
      ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ auxDef_269 b v z := fun z hz =>
    hL L Ω F b hb z (of_alg_hom_lem_203 hz) (cl.aux_sym_5160 Ω F z hz).1
  obtain ⟨n₀, v₀, -, hv₀⟩ := list (aux_sym_8326 X.x π₀.1 π₀.2) fun c h => by
    have hr : algebraMap Ω F (π₀.2 - π₀.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 h₀).2.2.symm
    rw [aux_sym_8326, div_eq_iff hr, sub_eq_iff_eq_add, ← map_mul, ← map_add] at h
    exact hx _ h
  have g₀ := (hIn L Ω F b hb X.x B p _ hp π₀ h₀ ((hv₀ _).2 ⟨0, rfl⟩)).2
  obtain ⟨n, v, inj, aux_sym_6589⟩ := list _ ((hI L Ω F b hb _ _).2 g₀).2.2.1
  choose π hπ hg using fun i => aux_sym_1499 L Ω F b hb X.x B p (v i) hp hx ((aux_sym_6589 _).2 ⟨i, rfl⟩)
  obtain ⟨S, V, e, hV, he⟩ := hR L Ω F b hb _ v (fun i => aux_sym_8326 X.x (π i).1 (π i).2) inj hg
  have full : auxDef_269 b V.v (∑ π ∈ B.offDiag, algHomDef_5 X.x p π) := fun w => (aux_sym_6589 w).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by rw [(he _).1, e.apply_symm_apply, hi]⟩, fun ⟨i, hi⟩ => ⟨e i, (he i).1 ▸ hi⟩⟩
  have int : ∀ i, ∀ ρ ∈ B.offDiag, V.v i (algHomDef_5 X.x p ρ) ≤ 1 := fun i =>
    (he i).1 ▸ (hIn L Ω F b hb X.x B p _ hp _ (hπ _) (hg (e i))).1
  refine ⟨S, V, _, hV, ⟨full, aux_sym_5212, fun i => ⟨_, hπ _, (he i).2⟩, ⟨p, hp, fun ρ hρ => ⟨fun y hy =>
    (hPl L Ω F b hb X.x B p y hp hx).1 hy ρ hρ, fun i => int i ρ hρ⟩⟩, fun y => (hPl L Ω F b hb X.x B p y hp hx).2,
    fun β hβ => ?_⟩, fun w => (full w).symm.trans ⟨aux_sym_1499 L Ω F b hb X.x B p w hp hx, fun ⟨ρ, hρ, h⟩ =>
      (hIn L Ω F b hb X.x B p w hp ρ hρ h).2⟩⟩
  rw [AuxStruct285.aux_sym_8954, (hV.sum_lem_128 _ _ (int β.1)).1]
  exact β.2.sum_mem_of_finset_lem_38 cl.aux_sym_3120 _ _ _ (aux_sym_10283 L Ω F b S V hb hV X.x B p β hp _ (hπ _) (he _).2 hβ)

end aux_sym_5167.AuxNs6291.AuxNs6813
