import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_le_lem_3286 : IsArtinGaloisEqPred86 := by
  intro hC hP hG h_mem_hyp_3442 L Ω F _ _ _ _ _ _ b S V hb hV
  have cl : ∀ i (l : L), V.v i (IsAbelianHeightsLePred24 Ω l : F) ≤ 1 := fun i l => by rw [hV.ext]; exact hb.abelian_heights_le_lem_6 l
  have matrix_linear_dvd_of_ideal_prime_lem : ∀ i f, ArtinGaloisNs1820 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l := fun i f => by
    rw [(hG L Ω F b hb _ f).1 (hV.ext i)]
    refine and_congr_right fun hf => forall_congr' fun l => not_congr ?_
    rw [← hV.core_arithmetic_eq_zero_lem_196 _ _ (hV.core_arithmetic_le_lem_5036 hf (cl i l)), hV.core_arithmetic_eq_lem_7778 hf (cl i l), hV.val_iff_lem_208, sub_eq_zero]
  have submoduleZmodDef_2 : ∀ i, ArtinGaloisNs1820 b (V.v i) (V.z i) := fun i => (matrix_linear_dvd_of_ideal_prime_lem i _).2 ⟨(hV.frame i).1, fun l h => by
    have := (S.X i).hD
    rw [← (hV.frame i).2, h] at this
    simp at this⟩
  have ex : ∀ i, SchemesCurvesNs66 b (V.v i) := fun i => by
    have := (hC.artinGaloisDef_748 Ω F _ ((hG L Ω F b hb _ _).2 (submoduleZmodDef_2 i)).2.2.1).1
    exact (h_mem_hyp_3442 L Ω F b hb _ _ (submoduleZmodDef_2 i)).2.2 inferInstance
  have scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1 := fun i a ha => by
    obtain ⟨c, hc⟩ := (ex i).2 a
    exact ⟨c⁻¹, by rw [hV.core_arithmetic_le_lem_834, map_inv₀, ← hc, inv_mul_cancel₀ (by simpa using ha)]⟩
  have const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 →
      V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l := fun i c l h => hV.core_arithmetic_eq_lem_18132 (hb.abelian_heights_le_lem_6 l) h
  have matrixLinearDef_666 : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a :=
    fun i c l a h ha => by
      rw [Algebra.smul_def, hV.zmod_le_lem_74 _ _ _ (by rw [hV.ext]; exact hb.core_arithmetic_le_lem_884 h) ha, const i c l h,
        Algebra.smul_def]
  have sl : ∀ (β : S.CoreArithmeticNs3758) a (c : Ω), V.v β.1 (c • a) = 1 → V.idealIdealDef Ω β a = β.2.nat_deg_exists_lem (V.red β.1 (c • a)) := fun β a c h => by
    have h' := Classical.epsilon_spec (p := fun c : Ω => V.v β.1 (c • a) = 1) ⟨c, h⟩
    unfold CoreArithmeticNs3360.idealIdealDef
    generalize Classical.epsilon (α := Ω) _ = e at h' ⊢
    have c0 : c ≠ 0 := by rintro rfl; simp at h
    have e1 : e • a = (e / c) • c • a := by rw [smul_smul, div_mul_cancel₀ _ c0]
    have h1 : b (e / c) = 1 := by rwa [e1, hV.core_arithmetic_le_lem_834, h, mul_one] at h'
    obtain ⟨l, hl⟩ := hb.residue _ h1.le
    rw [e1, matrixLinearDef_666 _ _ l _ hl h.le, Algebra.smul_def, β.2.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 ((hb.core_arithmetic_iff_lem_628 hl).1 h1)]
  refine ⟨ex, hV.core_arithmetic_le_lem_834, scale, hV.core_arithmetic_eq_zero_lem_278, hV.ideal_iff_lem_106, fun i a => hV.core_arithmetic_eq_lem_6620, fun i a a' => hV.core_arithmetic_eq_lem_7778,
    fun i a n h => hV.abs_sum_le_lem_66 h n, fun i a => hV.core_arithmetic_ne_zero_lem_542, fun i J s a h => (hV.sum_eq_lem_1344 s a h).1,
    fun i J s a h => (hV.prod_le_lem_10 s a h).1, const, matrixLinearDef_666, fun i f p p' hf h => ?_, matrix_linear_dvd_of_ideal_prime_lem, submoduleZmodDef_2, sl, fun β a a' ha ha' => ?_,
    fun β c hc => ?_⟩
  · have hp : ∀ n : ℕ, V.v i (f ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hf
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)),
      aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree)), (hV.sum_eq_lem_1344 _ _ fun n _ => by
        rw [hV.core_arithmetic_le_lem_834]; exact mul_le_one' (hb.core_arithmetic_le_lem_884   (h n)) (hp n)).1]
    exact Finset.sum_congr rfl fun n _ => by rw [matrixLinearDef_666 _ _ _ _ (h n) (hp n), hV.abs_sum_le_lem_66 hf]
  · obtain ⟨c, h⟩ := scale β.1 a ha
    obtain ⟨c', h'⟩ := scale β.1 a' ha'
    have e : (c * c') • (a * a') = c • a * c' • a' := (smul_mul_smul_comm c a c' a').symm
    rw [sl β _ (c * c') (by rw [e, map_mul, h, h', one_mul]), e, sl β a c h, sl β a' c' h', hV.zmod_le_lem_74 _ _ _ h.le h'.le,
      hC.val_eq_lem_308 _ _ _ _ _ ((hV.core_arithmetic_iff_lem_1046 h.le).1 h) ((hV.core_arithmetic_iff_lem_1046 h'.le).1 h')]
  · have e : c⁻¹ • algebraMap Ω F c = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [sl β _ c⁻¹ (by simp [e]), e, hV.ideal_iff_lem_106, β.2.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
