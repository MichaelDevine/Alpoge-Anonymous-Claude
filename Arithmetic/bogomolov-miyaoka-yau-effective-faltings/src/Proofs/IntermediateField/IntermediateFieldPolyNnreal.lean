import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_31364 : auxDef_8437 := by
  intro hC hG hK h_step_24630 L Ω F _ _ _ _ _ _ b S V hb hV f hf g hg
  have k := hK L Ω F b S V hb hV
  have ch := h_step_24630 L Ω F b S V hb hV f hf
  have hf' : auxDef_269 b V.v f⁻¹ := fun w => by
    rw [← hf w]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_step_24630 L Ω F b S V hb hV _ hf'
  have aux_sym_1305 : f ≠ 0 := by simpa using ch.aux_sym_1074 0
  have u1 : ∀ i, V.v i f = 1 := fun i => ((hG L Ω F b hb _ _).2 (ch.aux_sym_3533 i)).1
  obtain ⟨n, hn⟩ := aux_exists_lem_39 hC (inv_ne_zero aux_sym_1305) (a := g) (by simpa using hg.1)
  obtain ⟨R, hR⟩ := ch.ring
  obtain ⟨R', hR'⟩ := ch'.ring
  refine ⟨n + 1, fun ν => ?_⟩
  have g1 : aux_sym_2745 Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge (ch.const _ (hb.aux_le_lem_15 ν))) (hR.ge hg))
  have g2 : aux_sym_2745 Ω ν * g * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
    rw [mul_assoc]
    exact hR'.le (R'.mul_mem (hR'.ge (ch'.const _ (hb.aux_le_lem_15 ν))) (hR'.ge ⟨hn, fun i => by simpa [u1] using hg.2 i⟩))
  generalize aux_sym_2745 Ω ν * g = h at g1 g2
  have s1 : f ^ (n + 1) + h ∈ V.A Ω f := hR.le (R.add_mem (R.pow_mem (hR.ge ch.self) _) (hR.ge g1))
  have aux_sym_5923 : ∀ β, V.aux_sym_8954 (f ^ (n + 1) + h) β ↔ V.aux_sym_8954 f β := fun β => by
    have h2 := ch'.reg _ g2 β
    unfold AuxStruct285.aux_sym_8954 at h2 ⊢
    rw [hV.aux_sym_6601 _ _ _ (g1.2 _) (by simp [u1]), hV.aux_eq_lem_5221 (by simp [u1]), hV.aux_eq_lem_11444 (u1 _)] at h2
    rw [hV.aux_sym_3771 _ _ _ (by simp [u1]) (g1.2 _), hV.aux_eq_lem_5221 (u1 _).le]
    exact aux_iff_lem_1602 hC _ ((hV.aux_iff_lem_2068 (u1 _).le).1 (u1 _)) n (ch.reg h g1 β) h2
  refine ⟨fun w => ⟨fun hw => (hf w).1 ?_, ?_⟩, fun x => aux_iff_lem_1602 hC x aux_sym_1305 n (g1.1 x) (g2.1 x), aux_sym_5923⟩
  · have he := fun c => (hw c).1
    have h1 := ((hG L Ω F b hb w _).1 he).1 hw
    have h2 : w f ≤ 1 := not_lt.1 fun h2 => by
      have h3 : w f⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h2).le
      have h4 : w ((f ^ (n + 1) + h) * f⁻¹ ^ n) ≤ 1 := by
        rw [map_mul, map_pow]; exact mul_le_one' h1.1 (pow_le_one₀ zero_le h3)
      refine h2.not_ge ?_
      convert w.map_sub_le h4 (ch'.val _ g2 w he h3).1 using 2
      rw [inv_pow]
      field_simp
      ring
    exact ((hG L Ω F b hb w _).1 he).2 ⟨h2, fun l hl => ((ch.val _ s1 w he h2).2 l hl).elim h1.2⟩
  · rintro ⟨i, rfl⟩
    refine (k.aux_sym_3533 i _).2 ⟨s1.2 i, fun l hl => ?_⟩
    obtain ⟨P, hP⟩ := aux_lem_24872 hC ((k.aux_sym_3533 i f).1 (ch.aux_sym_3533 i)).2
    exact hP ((aux_sym_5923 ⟨i, P⟩).1 (by unfold AuxStruct285.aux_sym_8954; rw [hl]; exact P.aux_sym_1816 hC.fld_124 l))

end aux_sym_5167.AuxNs6291.AuxNs6813
