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

namespace AuxNs3169

lemma aux_le_lem_6996 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 3 ^ G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_step_47766⟩, aux_sym_6565⟩ := hL
  have aux_sym_6294 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) (b + 2)) (h_step_47766 b)
  have aux_sym_8526 : id ≤ G := fun b => le_trans (by simp) (aux_sym_6294 b)
  have h3 : ∀ b, 3 ^ b ≤ G b := by
    intro b
    refine le_trans ?_ (h_step_47766 b)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · norm_num
    · exact le_trans (Nat.pow_le_pow_left (by omega) b)
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hA : G (g + 1) ≤ G (G g) := hmono (by have := aux_sym_6294 g; omega)
  have hB : G (G (G g)) ≤ G^[99] g := by
    have := Function.monotone_iterate_of_id_le aux_sym_8526 (show 3 ≤ 99 by norm_num) g
    simpa [Function.iterate_succ_apply'] using this
  calc 3 ^ G (g + 1) ≤ 3 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) hA
    _ ≤ G (G (G g)) := h3 _
    _ ≤ G^[99] g := hB
    _ ≤ G' g := aux_sym_6565 g

lemma exp_le_lem_262 (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h := Real.exp_one_lt_d9
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) n

lemma aux_le_lem_2193 (m : ℤ) : 1 ≤ aux_sym_6549 m :=
  Finset.one_le_prod₀ fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

end AuxNs3169

theorem AuxNs3169 : auxDef_6586 := by
  intro G G' hL hP g d aux_sym_4448 f N q hd hD hN hq hw aux_sym_7014 aux_sym_10234 aux_sym_619 hz2
  have aux_sym_2075 := hP (g + 1) d (by omega)
  set ε' : ℝ := 1 / (((g + 1 : ℕ) : ℝ) + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have h_step_35997 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from
        RingHom.ext_int _ _, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hb := aux_sym_279.AuxNs4892.bound AuxNs3056 aux_lem_16388 ε'
    (G (g + 1) : ℝ) hε0 f N q (fun aux_sym_3294 α => aux_sym_2075 ℚ E (by simp) aux_sym_3294 α) hD hN hq (hw E) hs
    aux_sym_7014 aux_sym_619 aux_sym_10234 hz2
  refine hb.trans ?_
  have h_step_3470 := AuxNs3169.aux_le_lem_2193 (f.leadingCoeff * f.discr)
  have aux_sym_4200 : Real.exp (G (g + 1) : ℝ) ≤ (G' g : ℝ) := by
    refine (AuxNs3169.exp_le_lem_262 _).trans ?_
    exact_mod_cast AuxNs3169.aux_le_lem_6996 hL g
  have aux_sym_5406 : aux_sym_6549 (f.leadingCoeff * f.discr) ^ (1 + ε') ≤
      aux_sym_6549 (f.leadingCoeff * f.discr) ^ (1 + 1 / ((g : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le h_step_3470 (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact mul_le_mul aux_sym_4200 aux_sym_5406 (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_7962.AuxNs2938
