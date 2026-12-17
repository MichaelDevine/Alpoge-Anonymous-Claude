module
public import Proofs.Measure.MeasureZmodNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ) {N Q : σ → ℕ}

theorem aux_le_lem_10659 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {B' : aux_sym_1797 → Box Q}
    {Z : aux_sym_1797 → Box N} (h : AuxNs2909 (aux_sym_352 B' Z)) {T : ℝ} (hT : 0 < T) (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (π : Pl) :
    aux_sym_297 (fun o => auxDef_11651 e (B' o) (Z o) π = true) ≤ (T ^ 8)⁻¹ := by
  classical
  let f : Box Q × Box N →+ ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) :=
    { toFun := fun p => (p.1 (e.lo π), p.2 (e.lo π)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(Pi.single (e.lo π) x, Pi.single (e.lo π) y), by simp [f]⟩
  have hU : AuxNs2909 (⇑f ∘ aux_sym_352 B' Z) := h.comp (aux_lem_30302 f hf)
  have h2 := aux_sym_1069.aux_eq_lem_2616 hU
    (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val)
  have h3 : aux_sym_297 (fun o => auxDef_11651 e (B' o) (Z o) π = true) =
      aux_sym_4249.aux_sym_10343.aux_sym_297 (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val) := by
    rw [← h2]
    exact aux_sym_1069.aux_eq_lem_4678 fun o => by simp [auxDef_11651, f]
  have key : ∀ (inst : DecidablePred fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
      Q (e.lo π) ≤ p.1.val + p.2.val),
      ((Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val).card : ℝ) ≤ N (e.lo π) * N (e.lo π) := by
    intro inst
    have hS : (Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val) ⊆
        (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ Finset.univ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_filter]
      have h4 := ZMod.val_lt p.2
      have h5 := hp.2
      exact ⟨⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩
    have hX : (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val).card ≤
        N (e.lo π) := by
      have h1 := Finset.card_le_card_of_injOn (fun x : ZMod (Q (e.lo π)) => x.val)
        (s := Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val)
        (t := Finset.Ico (Q (e.lo π) - N (e.lo π)) (Q (e.lo π)))
        (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq,
            Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
          exact ⟨hx, ZMod.val_lt x⟩)
        (fun x _ y _ hxy => ZMod.val_injective _ hxy)
      rw [Nat.card_Ico] at h1
      omega
    have h7 : ((Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ
        (Finset.univ : Finset (ZMod (N (e.lo π))))).card ≤ N (e.lo π) * N (e.lo π) := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_right _ hX
    have aux_sym_10106 := (Finset.card_le_card hS).trans h7
    exact_mod_cast aux_sym_10106
  have h_step_17208 : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have aux_sym_6804 : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_44833 : 0 < T ^ 8 := by positivity
  rw [h3]
  unfold aux_sym_4249.aux_sym_10343.aux_sym_297
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, div_le_iff₀ (mul_pos h_step_17208 aux_sym_6804)]
  refine (key _).trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ h_step_44833]
  nlinarith [mul_le_mul_of_nonneg_right (hQ (e.lo π)) aux_sym_6804.le]

end aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460
