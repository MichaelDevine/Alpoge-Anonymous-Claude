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

namespace AuxNs3467

theorem aux_sym_4968 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (g : ℕ) :
    Real.exp (G g) ≤ (G^[99] g : ℕ) := by
  have aux_sym_8526 : id ≤ G := fun b => by
    have h : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    exact (show b ≤ b + 2 by omega).trans (h.le.trans (hG.2 b))
  have h1 : 1 ≤ G g := le_trans (Nat.succ_le_of_lt (by positivity)) (hG.2 g)
  have h3 : 3 ^ G g ≤ G (G g) := by
    calc 3 ^ G g ≤ (G g + 2) ^ G g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have h_step_46925 : G (G g) ≤ G^[99] g := by
    have := Function.iterate_add_apply G 97 2 g
    rw [show 97 + 2 = 99 from rfl] at this
    rw [this]
    exact Function.id_le_iterate_of_id_le aux_sym_8526 97 (G^[2] g)
  have he : Real.exp (G g) ≤ (3 : ℝ) ^ G g := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc Real.exp (G g) ≤ (3 : ℝ) ^ G g := he
    _ ≤ (G^[99] g : ℕ) := by exact_mod_cast h3.trans h_step_46925

end AuxNs3467

theorem AuxNs3467 : auxDef_8114 := by
  intro G G' hL hP g d aux_sym_4448 y hy hg a b
  have aux_sym_10018 := aux_lem_16388
  have aux_sym_6653 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hg
    · exact h
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, aux_sym_6653⟩, ⟨0, aux_sym_6653⟩)⟩
  have hg1 : finrank ℚ ℚ ≤ g := by rw [Module.finrank_self]; omega
  set ε : ℝ := 1 / (g + 1) with h_step_14735
  have hε : 0 < ε := by positivity
  set B : ℝ := (G g : ℝ)
  have hB := hP g d aux_sym_4448
  set P : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) with h_step_45036
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (hy.ne (Finset.mem_Ioi.1 hj).ne)
  have h_step_3470 : 0 < aux_sym_6549 P :=
    Finset.prod_pos fun p hp => by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have key := hB ℚ hg1 (fun i => (y i : ℚ)) (Int.cast_injective.comp hy)
  have hH : diffHeight_2 (fun i => (y i : ℚ)) =
      Real.log ((⨆ p : Fin d × Fin d, |y p.1 - y p.2| : ℤ) : ℝ) := by
    have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
    refine Eq.trans ?_ this
    unfold diffHeight_2
    congr 1
    ext p
    simp
  have hS : primeSum_2 (placeDef_6 fun i => (y i : ℚ)) ≤ Real.log (aux_sym_6549 P) := by
    obtain ⟨hfin, hsum⟩ := aux_sym_10018.2.2.2 P hP0
    rw [← hsum]
    refine (aux_sym_10018.1 ℚ _ _).2 hfin ?_
    intro w hw
    obtain ⟨i, j, a', b', hij, hlt⟩ := hw
    obtain ⟨c, hc⟩ := aux_sym_279.AuxNs3423.aux_lem_3144 y hij
    show w (P : ℚ) < 1
    have h1 : w ((y a' : ℚ) - y b') ≤ 1 := by
      have := aux_sym_279.AuxNs3423.aux_le_lem_6229 w (y a' - y b')
      push_cast at this
      exact this
    rw [h_step_45036, hc]
    push_cast
    rw [map_mul]
    calc w ((y i : ℚ) - y j) * w (c : ℚ) ≤ w ((y i : ℚ) - y j) * 1 :=
          mul_le_mul_of_nonneg_left (aux_sym_279.AuxNs3423.aux_le_lem_6229 w c) (apply_nonneg w _)
      _ < 1 := by rw [mul_one]; exact hlt.trans_le h1
  rw [hH, NumberField.discr_rat] at key
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at key
  set M : ℤ := ⨆ p : Fin d × Fin d, |y p.1 - y p.2| with hM
  have hab : |y a - y b| ≤ M :=
    le_ciSup (f := fun p : Fin d × Fin d => |y p.1 - y p.2|) (Set.finite_range _).bddAbove (a, b)
  have hab' : |((y a : ℝ) - y b)| ≤ (M : ℝ) := by exact_mod_cast hab
  have hR : 0 ≤ Real.exp B * aux_sym_6549 P ^ (1 + ε) := by positivity
  have aux_sym_4200 : Real.exp B ≤ (G' g : ℝ) :=
    (AuxNs3467.aux_sym_4968 hL.1 g).trans (by exact_mod_cast hL.2 g)
  calc |((y a : ℝ) - y b)| ≤ (M : ℝ) := hab'
    _ ≤ Real.exp B * aux_sym_6549 P ^ (1 + ε) := by
      rcases le_or_gt (M : ℝ) 0 with h | h
      · exact h.trans hR
      · rw [← Real.exp_log h, Real.rpow_def_of_pos h_step_3470, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ 1 + ε)
        nlinarith
    _ ≤ (G' g : ℝ) * aux_sym_6549 P ^ (1 + ε) := by gcongr

end aux_sym_5167.aux_sym_7962.AuxNs2938
