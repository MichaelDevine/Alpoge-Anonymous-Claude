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

namespace AuxNs6337

lemma aux_sym_6938 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G g * g ≤ G' g ∧ 1 ≤ G' g := by
  obtain ⟨⟨-, h_step_47766⟩, aux_sym_6565⟩ := hL
  have aux_sym_5406 : ∀ x : ℕ, x + 2 ≤ (x + 2) ^ (x + 2) := fun x => by
    simpa using Nat.pow_le_pow_right (show 0 < x + 2 by omega) (show 1 ≤ x + 2 by omega)
  have aux_sym_8526 : ∀ x, x ≤ G x := fun x => le_trans (by omega) (le_trans (aux_sym_5406 x) (h_step_47766 x))
  have h2 : G^[2] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun x => aux_sym_8526 x) (by norm_num : 2 ≤ 99) g
  have h_step_35702 : G^[2] g = G (G g) := rfl
  have hsq : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg := aux_sym_8526 g
  have hB := h_step_47766 (G g)
  have hmul : G g * g ≤ G g * G g := Nat.mul_le_mul_left _ hg
  have key : G g * g ≤ G (G g) := by nlinarith
  have one : 1 ≤ G (G g) := le_trans (Nat.one_le_two_pow.trans (by
    calc 2 ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left (by omega) _)) hB
  exact ⟨le_trans key (h_step_35702 ▸ h2.trans (aux_sym_6565 g)), le_trans one (h_step_35702 ▸ h2.trans (aux_sym_6565 g))⟩

lemma mono (hS : aux_decl_493) {f : ℤ[X]} {α β : ℂ} {ε B B' : ℝ} (h_step_45557 : B ≤ B')
    (h : ‖α - β‖ ≤ B * aux_sym_8815 f * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * aux_sym_6549 f.leadingCoeff *
        min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) *
          aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε) :
    ‖α - β‖ ≤ B' * aux_sym_8815 f * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B' * aux_sym_6549 f.leadingCoeff *
        min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) *
          aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := by
  have hR : 0 ≤ aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_nonneg (le_trans zero_le_one (hS.1 _).1) _
  have h_step_11615 : 0 ≤ aux_sym_6549 f.leadingCoeff := le_trans zero_le_one (hS.1 _).1
  have h_step_16192 : 0 ≤ aux_sym_6549 f.discr := le_trans zero_le_one (hS.1 _).1
  have hdb : 0 ≤ aux_sym_8815 f :=
    le_min (abs_nonneg _) (mul_nonneg h_step_16192 (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : 0 ≤ min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) :=
    le_min (abs_nonneg _) (mul_nonneg h_step_16192 (Real.sqrt_nonneg _))
  constructor
  · calc ‖α - β‖ ≤ B * aux_sym_8815 f * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := h.1
      _ ≤ B' * aux_sym_8815 f * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := by gcongr
  · calc _ ≤ _ := h.2
      _ ≤ _ := by gcongr

lemma aux_sym_7269 (hS : aux_decl_493) (hL : polyPrimeDef_9) {d : ℕ} (hd : 3 ≤ d)
    {ε aux_sym_7990 : ℝ} (hε : 0 < ε) (h_step_45533 : 0 ≤ aux_sym_7990) (hBc : numberFieldPlacePolyDef_6 d ε aux_sym_7990) {f : ℤ[X]}
    (hfd : f.natDegree = d) (hD : f.discr ≠ 0) {α β : ℂ} (hα : α ∈ f.rootSet ℂ)
    (hβ : β ∈ f.rootSet ℂ) :
    ‖α - β‖ ≤ aux_sym_7990 * d * aux_sym_8815 f * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ aux_sym_7990 * d * aux_sym_6549 f.leadingCoeff *
        min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) *
          aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
  have h_step_37854 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (0 : ℝ) < (aux_sym_279.AuxNs3570.aux_decl_365 f.discr f.leadingCoeff : ℝ) := by
    exact_mod_cast aux_sym_279.AuxNs3570.aux_lt_lem_496 _ _
  have h_step_9506 : (0 : ℝ) < (aux_sym_279.AuxNs3570.aux_decl_365 f.leadingCoeff f.discr : ℝ) := by
    exact_mod_cast aux_sym_279.AuxNs3570.aux_lt_lem_496 _ _
  have h_step_4046 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_step_37854)
  have r1 := hBc f (d * (d - 1))
    ((f.discr : ℚ) / (aux_sym_279.AuxNs3570.aux_decl_365 f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)))
    hfd hD hN
    (div_ne_zero (by exact_mod_cast hD)
      (pow_ne_zero _ (by exact_mod_cast (aux_sym_279.AuxNs3570.aux_lt_lem_496 _ _).ne')))
    (fun K _ _ γ w hγ =>
      aux_sym_279.AuxNs3570.le_of_poly_lem_27 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
    (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_step_37854)))
    (fun K _ _ γ w hγ =>
      aux_sym_279.AuxNs3570.le_of_poly_lem_23 w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
  have aux_sym_1252 := hBc f 1 ((d : ℚ) * f.discr /
      ((f.leadingCoeff : ℚ) * (aux_sym_279.AuxNs3570.aux_decl_365 f.leadingCoeff f.discr : ℚ))) hfd hD
    one_pos
    (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
      (mul_ne_zero (by exact_mod_cast h_step_37854)
        (by exact_mod_cast (aux_sym_279.AuxNs3570.aux_lt_lem_496 _ _).ne')))
    (fun K _ _ γ w hγ =>
      aux_sym_279.AuxNs3570.le_of_poly_lem_76 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have hS1 := hS.1
  have hR1 : 1 ≤ aux_sym_6549 (f.leadingCoeff * f.discr) := (hS1 _).1
  have h_step_52087 : aux_sym_6549 (f.leadingCoeff * f.discr) ^ (1 + ε) =
      aux_sym_6549 (f.leadingCoeff * f.discr) * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_one_add' (by linarith) (by linarith)
  have h_step_22698 : 0 ≤ aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
  have hRA := aux_sym_279.AuxNs3570.aux_eq_lem_9183 h_step_37854 hD
  have h_step_30612 : aux_sym_6549 (f.leadingCoeff * f.discr) =
      aux_sym_6549 f.discr * aux_sym_279.AuxNs3570.aux_decl_365 f.discr f.leadingCoeff := by
    rw [mul_comm]
    exact aux_sym_279.AuxNs3570.aux_eq_lem_9183 hD h_step_37854
  have h_step_31068 : aux_sym_6549 (f.leadingCoeff * f.discr) ≤ aux_sym_6549 f.leadingCoeff * aux_sym_6549 f.discr :=
    (hS1 _).2.2 _
  have h_step_34570 : 1 ≤ aux_sym_6549 f.discr := (hS1 _).1
  have h_step_21974 : aux_sym_6549 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_step_37854
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [h_step_52087] at r1 r2 aux_sym_1252
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 aux_sym_1252
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
  rw [Nat.cast_one, inv_one, Real.rpow_one] at aux_sym_1252
  have aux_sym_4200 : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
  rw [aux_sym_4200] at r1
  have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsq] at r2
  have aux_sym_8407 := aux_sym_279.AuxNs3570.aux_lem_27859 h_step_45533 h_step_22698 (by linarith) (by positivity) hP1 aux_sym_1538 h_step_30612 r1
  have aux_sym_6691 := aux_sym_279.AuxNs3570.aux_le_lem_462 h_step_45533 h_step_22698 (Real.sqrt_nonneg _) h_step_4046 aux_sym_1538 h_step_31068
    (by linarith) r2
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := aux_sym_279.AuxNs3570.aux_le_lem_5249 h_step_45533 h_step_22698 (abs_nonneg _) h_step_4046 h_step_9506
    (by linarith) h_step_21974 hRA aux_sym_1252
  unfold aux_sym_8815
  rw [hfd]
  exact ⟨aux_sym_279.AuxNs3570.aux_le_lem_3013 aux_sym_9087 aux_sym_8407, aux_sym_279.AuxNs3570.aux_le_lem_3013 aux_sym_5404 aux_sym_6691⟩

end AuxNs6337

theorem AuxNs6337 : auxDef_1425 := by
  intro G G' h_step_51950 hW g d aux_sym_4448
  show polyComplexNormDef_17 d (1 / ((g : ℝ) + 1)) (G' g)
  have h_step_42762 := AuxNs3056
  have hS := aux_lem_24919 h_step_42762
  have aux_sym_7648 := aux_lem_13688 h_step_42762
  obtain ⟨h_step_16681, aux_sym_4939⟩ := AuxNs6337.aux_sym_6938 h_step_51950 g
  have hε : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
  have hBc : numberFieldPlacePolyDef_6 d (1 / ((g : ℝ) + 1)) (G g) := hW g d aux_sym_4448
  intro f hfd hD α hα β hβ
  rcases lt_or_ge d 3 with hd | hd
  · by_cases aux_sym_5488 : d = 2
    · subst aux_sym_5488
      exact AuxNs6337.mono hS (by exact_mod_cast aux_sym_4939)
        (aux_sym_279.AuxNs3570.aux_sym_105 h_step_42762 hS hfd hD hα hβ _ hε)
    · refine AuxNs6337.mono hS (B := 0) (Nat.cast_nonneg _) ?_
      rw [aux_sym_279.AuxNs3570.aux_eq_lem_11947 (by omega) hα hβ]
      simp
  · have hle : (G g : ℝ) * d ≤ G' g := by
      have h1 : ((G g * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_step_16681
      have h2 : (d : ℝ) ≤ g := by exact_mod_cast aux_sym_4448
      push_cast at h1
      nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
    exact AuxNs6337.mono hS hle
      (AuxNs6337.aux_sym_7269 hS aux_sym_7648 hd hε (Nat.cast_nonneg _) hBc hfd hD hα hβ)

end aux_sym_5167.aux_sym_7962.AuxNs2938
