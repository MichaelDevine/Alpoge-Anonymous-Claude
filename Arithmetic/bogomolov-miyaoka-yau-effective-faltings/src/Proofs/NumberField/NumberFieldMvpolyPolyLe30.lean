import Proofs.NumberField.NumberFieldMvpolyPolyEq28
import Proofs.NumberField.NumberFieldPolyComplexLe5
import Proofs.NumberField.NumberFieldMvpolyPoly51
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff3
import Proofs.NumberField.NumberFieldPlacePolyLe12
import Proofs.NumberField.NumberFieldPlacePolyLe10
import Proofs.NumberField.NumberFieldPolyRingHomLe
import Proofs.NumberField.NumberFieldPolyNorm2
import Proofs.NumberField.NumberFieldMvpolyPolyEq25
import Proofs.NumberField.NumberFieldPolyAlgHomExists
import Proofs.NumberField.NumberFieldMvpolyPoly52
import Proofs.NumberField.NumberFieldMvpolyPoly58
import Proofs.NumberField.NumberFieldPolyRingHomLe4
import Proofs.NumberField.NumberFieldPolyAlgHomEq3
import Proofs.NumberField.NumberFieldPlacePolyLe7
import Proofs.NumberField.NumberFieldPlacePolyIff
import Proofs.Galois.GaloisNumberFieldPlaceIff
import Proofs.NumberField.NumberFieldPlacePolyLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe36
import Proofs.NumberField.NumberFieldPolyFinrankLe11
import Proofs.NumberField.NumberFieldMvpolyPolyEq26
import Proofs.General.AuxLemmas523
import Proofs.NumberField.NumberFieldPlaceMvpoly99

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open NumberField Height Module Polynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_279

lemma aux_le_lem_4824 (d : ℕ) : ((d : ℝ) + 1) ^ (d + 1) ≤ aux_sym_8728 d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : (d + 1) ^ (d + 1) ≤ 2 ^ (d + 2) ^ 3 :=
    calc (d + 1) ^ (d + 1) ≤ (2 ^ d) ^ (d + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (d + 2) ^ 3 := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc d * (d + 1) ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (d + 2) ^ 3 := by ring
  unfold aux_sym_8728
  exact_mod_cast h2

theorem aux_lem_17557 : mvpolyPolyCoeffDef_18 := by
  intro d G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with h_step_12248
  have h_step_7780 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG h_step_12248.symm
  have hpd : p.natDegree ≤ d := by
    have := aux_sym_8647.mvpoly_poly_le_lem_65 p d
    rwa [h_step_7780, ← h_step_12248] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at h_step_7780
    rw [← h_step_7780, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := aux_sym_8647.finset_coeff_ne_zero_of_poly_lem hp0 hpd
  have hfc : (aux_sym_8647.aux_sym_5098 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [aux_sym_8647.finset_coeff_eq_of_poly_lem_2]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (aux_sym_8647.poly_le_lem_167 p d t) hfc
  have aux_sym_706 : aux_sym_8647.aux_sym_5098 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have h_step_28887 : Squarefree ((aux_sym_8647.aux_sym_5098 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [aux_sym_8647.of_poly_lem_172]
    refine aux_sym_8647.of_poly_lem_188 (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← aux_sym_8647.of_poly_lem_172,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, h_step_7780]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← h_step_7780, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  have h_step_14704 : 0 ≤ L := (abs_nonneg _).trans (hLp 0 (Nat.zero_le _))
  have hc : ((d : ℝ) + 1) ^ (d + 1) * L ≤ aux_sym_8728 d * L :=
    mul_le_mul_of_nonneg_right (aux_le_lem_4824 d) h_step_14704
  refine ⟨aux_sym_8647.aux_sym_5098 p d t, t, htd, aux_sym_706, hfd,
    aux_sym_8647.ne_zero_of_poly_lem_6 h_step_28887, le_trans ?_ hc, ?_⟩
  · unfold size
    rcases (aux_sym_8647.aux_sym_5098 p d (t : ℤ)).support.eq_empty_or_nonempty with he | aux_sym_8036
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L := mul_nonneg (by positivity) h_step_14704
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036
        (fun i => ((aux_sym_8647.aux_sym_5098 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact aux_sym_8647.coeff_le_of_poly_lem_28 p d t htd L hLp k
  · intro x y
    rw [aux_sym_8647.eq_of_poly_lem_150, aux_sym_8647.mvpoly_eval_of_poly_lem_7 hpd, h_step_7780]

end aux_sym_5167.aux_sym_7962.AuxNs2938
