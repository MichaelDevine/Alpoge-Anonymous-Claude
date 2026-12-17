import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem IntermediateFieldPolyNs14.all {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (m : GaloisFinrankAlgHomStruct L t) {κ : Type}
    (s : Finset κ) (p : κ → aux_sym_3292 L t → Prop) (h : ∀ x ∈ s, AuxNs1717 (p x)) : AuxNs1717 fun b => ∀ x ∈ s, p x b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    simpa using m.both _ _ (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem IntermediateFieldPolyNs14.mono {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {p q : aux_sym_3292 L t → Prop}
    (h : AuxNs1717 p) (hq : ∀ b, p b → q b) : AuxNs1717 q := h.imp fun _ h => ⟨h.1, fun b hb => hq b (h.2 b hb)⟩

open IntermediateField Polynomial IntermediateFieldPolyNs14 in
theorem aux_lem_17891 : auxDef_2865 := by
  intro AuxStruct114 _ L Ω F _ _ _ _ _ _ t ht hg C
  have m := AuxStruct114.fld_761.mean L Ω t ht
  have := ht.closed
  have cs : ∀ a : Ω, AuxNs1717 fun b : aux_sym_3292 L t => a = 0 ∨ b.1 a = 1 := fun a =>
    (eq_or_ne a 0).elim (fun h => ⟨1, one_ne_zero, fun _ _ => Or.inl h⟩) fun h => ⟨a, h, fun _ => Or.inr⟩
  have aux_sym_5331 : ∀ p : Polynomial Ω, AuxNs1717 fun b : aux_sym_3292 L t => ∀ w, AuxNs4021 b.1 w C.X.x →
      w (aeval C.X.x p) ≤ 1 ∧ (w (aeval C.X.x p))⁻¹ ≤ 1 := fun p => by
    refine mono (m.both _ _ (cs p.leadingCoeff) (all m p.roots.toFinset _ fun a _ => cs a)) fun b hb w hw => ?_
    have e : w (aeval C.X.x p) = b.1 p.leadingCoeff := by
      conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
      rw [map_mul, map_mul, aeval_C, hw.alg_hom_eq_lem_94, map_multiset_prod, map_multiset_prod, Multiset.prod_eq_one, mul_one]
      simp only [Multiset.map_map, Multiset.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      rcases hb.2 a (Multiset.mem_toFinset.2 ha) with h | h <;> simpa [h] using (hw a).2
    rcases hb.1 with h | h <;> simp [e, h]
  have le : ∀ f : F, AuxNs1717 fun b : aux_sym_3292 L t => ∀ w, AuxNs4021 b.1 w C.X.x → w f ≤ 1 := fun f => by
    have := (AuxStruct114.aux_sym_5632.aux_sym_5160 Ω F C.X.x fun c h => by simpa [h] using C.X.hD).1
    obtain ⟨p, hp, h0⟩ := Algebra.IsIntegral.isIntegral (R := Ω⟮C.X.x⟯) f
    refine mono (all m (Finset.range p.natDegree) (fun i b => ∀ w, AuxNs4021 b.1 w C.X.x → w (p.coeff i : F) ≤ 1)
      fun i _ => ?_) fun b hb w hw => not_lt.1 fun h1 => ?_
    · obtain ⟨u, v, h⟩ := (mem_adjoin_simple_iff Ω _).1 (p.coeff i).2
      refine mono (m.both _ _ (aux_sym_5331 u) (aux_sym_5331 v)) fun b hb w hw => ?_
      rw [h, map_div₀, div_eq_mul_inv]
      exact mul_le_one' (hb.1 w hw).1 (hb.2 w hw).2
    · rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
        add_eq_zero_iff_eq_neg] at h0
      have := w.map_sum_lt (s := Finset.range p.natDegree) (f := fun i => algebraMap _ F (p.coeff i) * f ^ i)
        (pow_ne_zero p.natDegree (zero_lt_one.trans h1).ne') fun i hi => by
          rw [map_mul, map_pow]
          exact (mul_le_of_le_one_left' (hb i hi w hw)).trans_lt (pow_lt_pow_right₀ h1 (Finset.mem_range.1 hi))
      rw [h0] at this
      simp at this
  refine fun f aux_sym_1305 => mono (m.both _ _ (le f) (le f⁻¹)) fun b hb w hw => (hb.1 w hw).antisymm ?_
  simpa [inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero w).2 aux_sym_1305))] using hb.2 w hw

end aux_sym_5167.AuxNs6291.AuxNs6143
