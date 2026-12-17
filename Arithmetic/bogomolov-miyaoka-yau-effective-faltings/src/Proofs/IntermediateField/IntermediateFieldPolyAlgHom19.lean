import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_29252 : auxDef_785 := by
  intro hC hP hG h_step_44704 L Ω F _ _ _ _ _ _ b S V hb hV
  have cl : ∀ i (l : L), V.v i (aux_sym_2745 Ω l : F) ≤ 1 := fun i l => by rw [hV.ext]; exact hb.aux_le_lem_15 l
  have aux_sym_3533 : ∀ i f, AuxNs4021 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l := fun i f => by
    rw [(hG L Ω F b hb _ f).1 (hV.ext i)]
    refine and_congr_right fun hf => forall_congr' fun l => not_congr ?_
    rw [← hV.aux_sym_2057 _ _ (hV.aux_le_lem_7799 hf (cl i l)), hV.aux_eq_lem_5028 hf (cl i l), hV.aux_sym_4371, sub_eq_zero]
  have aux_sym_9587 : ∀ i, AuxNs4021 b (V.v i) (V.z i) := fun i => (aux_sym_3533 i _).2 ⟨(hV.frame i).1, fun l h => by
    have := (S.X i).hD
    rw [← (hV.frame i).2, h] at this
    simp at this⟩
  have ex : ∀ i, AuxNs652 b (V.v i) := fun i => by
    have := (hC.aux_sym_5160 Ω F _ ((hG L Ω F b hb _ _).2 (aux_sym_9587 i)).2.2.1).1
    exact (h_step_44704 L Ω F b hb _ _ (aux_sym_9587 i)).2.2 inferInstance
  have scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1 := fun i a ha => by
    obtain ⟨c, hc⟩ := (ex i).2 a
    exact ⟨c⁻¹, by rw [hV.aux_eq_lem_1998, map_inv₀, ← hc, inv_mul_cancel₀ (by simpa using ha)]⟩
  have const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 →
      V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l := fun i c l h => hV.alg_hom_eq_lem_282 (hb.aux_le_lem_15 l) h
  have aux_sym_4713 : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a :=
    fun i c l a h ha => by
      rw [Algebra.smul_def, hV.aux_sym_6601 _ _ _ (by rw [hV.ext]; exact hb.aux_le_lem_1249 h) ha, const i c l h,
        Algebra.smul_def]
  have sl : ∀ (β : S.aux_sym_10325) a (c : Ω), V.v β.1 (c • a) = 1 → V.aux_sym_120 Ω β a = β.2.aux_sym_61 (V.red β.1 (c • a)) := fun β a c h => by
    have h' := Classical.epsilon_spec (p := fun c : Ω => V.v β.1 (c • a) = 1) ⟨c, h⟩
    unfold AuxStruct285.aux_sym_120
    generalize Classical.epsilon (α := Ω) _ = e at h' ⊢
    have c0 : c ≠ 0 := by rintro rfl; simp at h
    have e1 : e • a = (e / c) • c • a := by rw [smul_smul, div_mul_cancel₀ _ c0]
    have h1 : b (e / c) = 1 := by rwa [e1, hV.aux_eq_lem_1998, h, mul_one] at h'
    obtain ⟨l, hl⟩ := hb.residue _ h1.le
    rw [e1, aux_sym_4713 _ _ l _ hl h.le, Algebra.smul_def, β.2.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 ((hb.iff_of_alg_hom_lem_24 hl).1 h1)]
  refine ⟨ex, hV.aux_eq_lem_1998, scale, hV.aux_eq_zero_lem_566, hV.aux_lem_22769, fun i a => hV.aux_eq_lem_4339, fun i a a' => hV.aux_eq_lem_5028,
    fun i a n h => hV.aux_eq_lem_5221 h n, fun i a => hV.aux_eq_lem_11444, fun i J s a h => (hV.sum_lem_128 s a h).1,
    fun i J s a h => (hV.prod_le_of_finset_lem_4 s a h).1, const, aux_sym_4713, fun i f p p' hf h => ?_, aux_sym_3533, aux_sym_9587, sl, fun β a a' ha ha' => ?_,
    fun β c hc => ?_⟩
  · have hp : ∀ n : ℕ, V.v i (f ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hf
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)),
      aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree)), (hV.sum_lem_128 _ _ fun n _ => by
        rw [hV.aux_eq_lem_1998]; exact mul_le_one' (hb.aux_le_lem_1249   (h n)) (hp n)).1]
    exact Finset.sum_congr rfl fun n _ => by rw [aux_sym_4713 _ _ _ _ (h n) (hp n), hV.aux_eq_lem_5221 hf]
  · obtain ⟨c, h⟩ := scale β.1 a ha
    obtain ⟨c', h'⟩ := scale β.1 a' ha'
    have e : (c * c') • (a * a') = c • a * c' • a' := (smul_mul_smul_comm c a c' a').symm
    rw [sl β _ (c * c') (by rw [e, map_mul, h, h', one_mul]), e, sl β a c h, sl β a' c' h', hV.aux_sym_6601 _ _ _ h.le h'.le,
      hC.aux_sym_7194 _ _ _ _ _ ((hV.aux_iff_lem_2068 h.le).1 h) ((hV.aux_iff_lem_2068 h'.le).1 h')]
  · have e : c⁻¹ • algebraMap Ω F c = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [sl β _ c⁻¹ (by simp [e]), e, hV.aux_lem_22769, β.2.aux_lem_603 hC.aux_sym_7194]

end aux_sym_5167.AuxNs6291.AuxNs6813
