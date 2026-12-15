import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_9920 : IsArtinGaloisEqPred1300 := by
  intro hC hG hK h_card_hyp_78 L Ω F _ _ _ _ _ _ b S V hb hV f hf g hg
  have k := hK L Ω F b S V hb hV
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hf
  have hf' : IsMatrixIffPred b V.v f⁻¹ := fun w => by
    rw [← hf w]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_card_hyp_78 L Ω F b S V hb hV _ hf'
  have linear_recurrence_eq_lem_96 : f ≠ 0 := by simpa using ch.matrix_linear_ne_lem_12 0
  have u1 : ∀ i, V.v i f = 1 := fun i => ((hG L Ω F b hb _ _).2 (ch.matrix_linear_dvd_of_ideal_prime_lem i)).1
  obtain ⟨n, hn⟩ := artin_galois_prop_lem_204 hC (inv_ne_zero linear_recurrence_eq_lem_96) (a := g) (by simpa using hg.1)
  obtain ⟨R, hR⟩ := ch.ring
  obtain ⟨R', hR'⟩ := ch'.ring
  refine ⟨n + 1, fun ν => ?_⟩
  have g1 : IsAbelianHeightsLePred24 Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge (ch.const _ (hb.abelian_heights_le_lem_6 ν))) (hR.ge hg))
  have g2 : IsAbelianHeightsLePred24 Ω ν * g * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
    rw [mul_assoc]
    exact hR'.le (R'.mul_mem (hR'.ge (ch'.const _ (hb.abelian_heights_le_lem_6 ν))) (hR'.ge ⟨hn, fun i => by simpa [u1] using hg.2 i⟩))
  generalize IsAbelianHeightsLePred24 Ω ν * g = h at g1 g2
  have s1 : f ^ (n + 1) + h ∈ V.A Ω f := hR.le (R.add_mem (R.pow_mem (hR.ge ch.self) _) (hR.ge g1))
  have polynomial_rings_eq_lem_3886 : ∀ β, V.MatrixLinearNs2330 (f ^ (n + 1) + h) β ↔ V.MatrixLinearNs2330 f β := fun β => by
    have h2 := ch'.reg _ g2 β
    unfold CoreArithmeticNs3360.MatrixLinearNs2330 at h2 ⊢
    rw [hV.zmod_le_lem_74 _ _ _ (g1.2 _) (by simp [u1]), hV.abs_sum_le_lem_66 (by simp [u1]), hV.core_arithmetic_ne_zero_lem_542 (u1 _)] at h2
    rw [hV.zmod_le_lem_42 _ _ _ (by simp [u1]) (g1.2 _), hV.abs_sum_le_lem_66 (u1 _).le]
    exact artin_galois_iff_lem_646 hC _ ((hV.core_arithmetic_iff_lem_1046 (u1 _).le).1 (u1 _)) n (ch.reg h g1 β) h2
  refine ⟨fun w => ⟨fun hw => (hf w).1 ?_, ?_⟩, fun x => artin_galois_iff_lem_646 hC x linear_recurrence_eq_lem_96 n (g1.1 x) (g2.1 x), polynomial_rings_eq_lem_3886⟩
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
    refine (k.matrix_linear_dvd_of_ideal_prime_lem i _).2 ⟨s1.2 i, fun l hl => ?_⟩
    obtain ⟨P, hP⟩ := matrix_linear_exists_lem_1142 hC ((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (ch.matrix_linear_dvd_of_ideal_prime_lem i)).2
    exact hP ((polynomial_rings_eq_lem_3886 ⟨i, P⟩).1 (by unfold CoreArithmeticNs3360.MatrixLinearNs2330; rw [hl]; exact P.artin_galois_eq_lem_1500 hC.val_fld_270 l))

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
