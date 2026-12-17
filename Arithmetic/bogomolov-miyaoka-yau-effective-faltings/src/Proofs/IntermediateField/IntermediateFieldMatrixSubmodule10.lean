import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldValuationMatrixLe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs6907 in
theorem aux_sym_1174 : auxDef_6601 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hL hN hS hl h
  have pre := hP.model.pre
  obtain ⟨d₀, hd₀, aux_sym_2539, -⟩ := h.aux_sym_6542
  have aux_sym_7933 : ∀ j, la j ≠ 0 := fun j h0 => by simpa [h0] using hl.size j
  have aux_sym_1028 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∃ β, aux_sym_6738 M P β V ∧ V.valuation (aux_sym_4166 M P β) = 1 ∧
      aux_sym_6786 d V = V.valuation (G β) ∧ (V = ⊤ ∨ ∃ y : aux_sym_9762 Ω F, y.R = V ∧ M.sp y = β) := fun V hV => by
    obtain ⟨β, hO, hc⟩ := aux_lem_17129 (X := E.X) o.k o.aux_sym_3262 hB pre V hV
    refine ⟨β, ⟨hO, ?_⟩, eq_of_valuation_alg_hom_lem_8 hP hV hO, (aux_sym_2539 V).trans (hd₀.size β V hO), hc⟩
    rw [← V.valuation_le_one_iff, map_div₀, eq_of_valuation_alg_hom_lem_8 hP hV hO, div_one, V.valuation_le_one_iff]
    exact mem_of_valuation_nnreal_lem_2 hP hO _ (.inr rfl)
  have fill : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
      i.s • up F e ∈ aux_sym_5846 (aux_sym_7356 d) V ⊓ aux_sym_5846 (aux_sym_7356 d') V := fun V hV i hi e => by
    obtain ⟨β, hβ, hx, hs, -⟩ := aux_sym_1028 V hV
    have a0 : G β * aux_sym_4166 M P β ^ k β ≠ 0 := mul_ne_zero (hG.aux_sym_1281.ne β) (pow_ne_zero _ fun h0 => by simp [h0] at hx)
    have a1 : i.s / (G β * aux_sym_4166 M P β ^ k β) ∈ V := by
      rw [← aux_lem_474 V a0, map_mul, map_pow, hx, one_pow, mul_one, ← hs]
      exact Finset.le_sup (f := fun i => V.valuation i.s) hi
    convert h.fill β V hβ (Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
      aux_lem_24988 (hV (e j / la j)) (aux_mem_lem_2274 a0 a1 ⟨j, rfl⟩)) using 1
    ext j
    · have := (map_ne_zero (algebraMap Ω F)).2 (aux_sym_7933 j)
      simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      field_simp
    · simp [up, Prod.snd_sum]
  refine ⟨⟨⟨?_, ?_⟩, fun V hV => ?_⟩, fun V hV i hi e => (fill V hV i hi e).1, fun V hV i hi e => (fill V hV i hi e).2⟩
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (h.aux_sym_8325.2.ge (Set.mem_insert _ _)))
    exact ⟨i, hi, h.aux_sym_8325.1 i hi ▸ one_ne_zero⟩
  · rw [eq_top_iff, h.aux_sym_8325.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (Submodule.smul_mem_iff _ (aux_sym_7933 j)).1 (Submodule.subset_span (.inr ⟨j, ?_⟩))
    simp [← Pi.single_smul]
  obtain ⟨β, hβ, hx, hs, hc⟩ := aux_sym_1028 V hV
  have h_step_8070 := o.fld_49 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at h_step_8070
  have hl : E.l.sup V.valuation = (V.valuation (M.gen E.X β))⁻¹ ^ 3 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h_step_8070
  have h_step_22868 := aux_eq_lem_955 o.k o.aux_sym_3262 hB pre hG.aux_sym_1281 hG.aux_sym_6598 hc
  have hsg := h.top β V hβ
  rw [map_pow, map_inv₀] at h_step_22868
  rw [map_div₀, map_mul, map_pow, hx, one_pow, mul_one, div_eq_mul_inv] at hsg
  refine ⟨by rw [hs, h_step_22868, hl, ← pow_mul, ← pow_mul, Nat.mul_comm],
    by rw [hsg, h_step_22868, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm], fun i hi j => ?_⟩
  have c1 : ∀ a, V.valuation (algebraMap Ω F a) ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (hV a)
  have a1 := aux_le_lem (LinearMap.proj j ∘ₗ LinearMap.fst F (Fin ρ → F) F) (V.valuation (G β)) (by
    rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩ <;> simpa [up, hx] using mul_le_of_le_one_right' (c1 _))
    (h.sec β V hβ _ (Finset.mem_image_of_mem _ hi))
  have a2 := (V.valuation_le_one_iff _).2 (aux_lem_11306 o.k o.aux_sym_3262 hB hP hF hc β (.inl rfl) j)
  rw [map_mul, map_div₀, hx, one_div] at a2
  rw [hs, ← sub_add_sub_cancel _ (i.g.2 * lam β j), ← mul_sub]
  refine V.valuation.map_add_le a1 ?_
  rw [map_mul]
  exact (mul_le_mul_left ((Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.g.2) hi).trans_eq hsg) _).trans
    ((mul_assoc _ _ _).trans_le (mul_le_of_le_one_right' a2))

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
