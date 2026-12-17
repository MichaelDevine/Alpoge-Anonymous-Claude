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

namespace AuxNs1755

theorem aux_le_lem_821 (d : ℕ) : (d : ℝ) + 1 ≤ aux_sym_8728 d := by
  unfold aux_sym_8728
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d ≤ 2 ^ (d + 2) ^ 3 := Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_add_right d 2).trans (Nat.le_self_pow (by norm_num) _))
  exact_mod_cast h1.trans h2

theorem aux_sym_8480 (d : ℕ) : finsetProdDef_4 d ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
  unfold finsetProdDef_4
  have h : ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ ∏ _i : Fin d, (2 : ℝ) ^ d := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [Fin.card_Ioi]; omega)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (d * d)) ^ 2 := by
        gcongr
    _ = (2 : ℝ) ^ (2 * d ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem aux_le_lem_9149 (d : ℕ) :
    finsetProdDef_4 d * ((d : ℝ) + 1) ^ (2 * d - 2) ≤ aux_sym_8728 d := by
  have hK := aux_sym_8480 d
  have h1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hle : d * (2 * d - 2) ≤ 2 * d ^ 2 :=
    (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans (le_of_eq (by ring))
  have h2 : ((d : ℝ) + 1) ^ (2 * d - 2) ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
    calc ((d : ℝ) + 1) ^ (2 * d - 2) ≤ ((2 : ℝ) ^ d) ^ (2 * d - 2) := by gcongr
      _ = (2 : ℝ) ^ (d * (2 * d - 2)) := by rw [pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hle
  have h4 : 4 * d ^ 2 ≤ (d + 2) ^ 3 := by nlinarith [Nat.zero_le d, Nat.zero_le (d * d * d)]
  unfold aux_sym_8728
  calc finsetProdDef_4 d * ((d : ℝ) + 1) ^ (2 * d - 2)
      ≤ (2 : ℝ) ^ (2 * d ^ 2) * (2 : ℝ) ^ (2 * d ^ 2) :=
        mul_le_mul hK h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (d + 2) ^ 3 := pow_le_pow_right₀ (by norm_num) h4

end AuxNs1755

theorem AuxNs1755 : auxDef_11104 := by
  intro d f hf hd
  have hs1 := le_of_poly_lem_3 f hf
  have hs0 : 0 ≤ size f := by linarith
  have hmm := alg_hom_complex_le_of_poly_lem_2 f d hd
  have aux_sym_2239 : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ aux_sym_8728 d * size f :=
    hmm.trans (mul_le_mul_of_nonneg_right (AuxNs1755.aux_le_lem_821 d) hs0)
  refine ⟨?_, fun z hz => (alg_hom_complex_le_of_poly_lem f hf z hz).trans aux_sym_2239,
    fun α hα => ?_, fun x y => ?_⟩
  · obtain ⟨α, hα⟩ := poly_complex_exists_lem f
    have key := norm_prod_le_of_poly_lem AuxNs3056 f hf α hα
    rw [← alg_hom_complex_of_poly_lem f α hα, hd] at key
    have hm0 : 0 ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := mahlerMeasure_nonneg _
    have hK : 0 ≤ finsetProdDef_4 d := by unfold finsetProdDef_4; positivity
    have hp : (0 : ℝ) ≤ size f ^ (2 * d - 2) := by positivity
    calc |(f.discr : ℝ)| ≤ finsetProdDef_4 d *
          (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 2) := key
      _ ≤ finsetProdDef_4 d * (((d : ℝ) + 1) * size f) ^ (2 * d - 2) := by gcongr
      _ = finsetProdDef_4 d * ((d : ℝ) + 1) ^ (2 * d - 2) * size f ^ (2 * d - 2) := by
          rw [mul_pow]; ring
      _ ≤ aux_sym_8728 d * size f ^ (2 * d - 2) :=
          mul_le_mul_of_nonneg_right (AuxNs1755.aux_le_lem_9149 d) hp
  · rw [← alg_hom_complex_of_poly_lem f α hα]
    exact aux_sym_2239
  · refine (mvpoly_eval_le_of_poly_lem_3 f d x y).trans ?_
    have hm : 0 ≤ max |(x : ℝ)| |(y : ℝ)| ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (AuxNs1755.aux_le_lem_821 d) hs0) hm

end aux_sym_5167.aux_sym_7962.AuxNs2938
