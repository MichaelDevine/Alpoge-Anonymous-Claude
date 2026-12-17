import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_21469 : auxDef_3284 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  have t0 : t ≠ 0 := by rintro rfl; exact ht.2 (by simp)
  obtain ⟨u, u0, hu, u1, aux_sym_8753⟩ : ∃ u : F, u ≠ 0 ∧ (∀ x, C x → x.aux_sym_61 u = 0) ∧ V.v β.1 u = 1 ∧ V.v (S.aux_sym_2786 β).1 u < 1 := by
    obtain ⟨c, hc⟩ := k.scale β.1 t t0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have h0 : c • t ≠ 0 := smul_ne_zero c0 t0
    have h1 : ∀ x, C x → x.aux_sym_61 (c • t) = 0 := fun x hx => by
      rw [Algebra.smul_def, x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 c0, ht.1 x hx]
    have h2 : V.v (S.aux_sym_2786 β).1 (c • t) ≠ 1 := fun h => ht.2 (by
      rw [← hc, k.smul, k.smul] at h
      exact (mul_left_cancel₀ (by simpa using c0) h).symm)
    rcases h2.lt_or_gt with h | h
    · exact ⟨_, h0, h1, hc, h⟩
    · exact ⟨_, inv_ne_zero h0, fun x hx => by rw [x.aux_eq_lem_15486 hC.aux_sym_7194 h0, h1 x hx, neg_zero], by simp [hc],
        by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  have aux_sym_7754 : ∀ a ∈ V.Loc β C, V.v (S.aux_sym_2786 β).1 a < 1 → V.AuxNs6466 β a := fun a ha h =>
    (aux_iff_lem_1017 hC).2 ⟨ha.2.1, (g.value a ha).1, by
      rw [aux_eq_lem_10310 hb g g' ha]; exact ((aux_iff_lem_1017 hC).1 (aux_lem_3412 hV h)).2.2⟩
  have aux_sym_6612 := (hV.aux_iff_lem_2068 u1.le).1 u1
  have he := (β.2.aux_iff_lem_967 aux_sym_6612).1 (aux_sym_7754 u ⟨fun x hx => Or.inr (hu x hx).ge, u1.le, aux_sym_8753.le⟩ aux_sym_8753).2
  have p2 : 0 < V.v (S.aux_sym_2786 β).1 u := by simpa [pos_iff_ne_zero] using u0
  refine ⟨_, p2, fun a ha h1 => not_lt.1 fun h => ?_⟩
  obtain ⟨e, aux_sym_7719⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  have aux_sym_5026 : V.red β.1 a ≠ 0 := fun h0 => by
    rw [h0, aux_sym_9762.aux_sym_210] at h1
    exact zero_ne_one h1
  have hp : V.v β.1 (a ^ e) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha.2.1
  have h2 : V.v (S.aux_sym_2786 β).1 (a ^ e / u) < 1 := by
    rw [map_div₀, div_lt_one₀ p2, map_pow]
    exact (pow_le_of_le_one zero_le ha.2.2 (by omega)).trans_lt h
  have h3 := (aux_sym_7754 (a ^ e / u) ⟨fun x hx => ?_, by rwa [map_div₀, u1, div_one], h2.le⟩ h2).2
  · rw [hV.aux_eq_lem_15086 hp u1, hV.aux_eq_lem_5221 ha.2.1, β.2.aux_iff_lem_967 (div_ne_zero (pow_ne_zero _ aux_sym_5026) aux_sym_6612),
      β.2.aux_eq_lem_10546 hC.aux_sym_7194 (pow_ne_zero _ aux_sym_5026) aux_sym_6612, β.2.aux_lem_108 hC.aux_sym_7194 aux_sym_5026, h1, aux_sym_7719] at h3
    omega
  · simpa [div_eq_mul_inv] using x.aux_sym_1014 hC.aux_sym_7194 (x.aux_lem_14900 hC (ha.1 x hx) e) (x.aux_lem_32867 hC u0 (hu x hx))

end aux_sym_5167.AuxNs6291.AuxNs6813
