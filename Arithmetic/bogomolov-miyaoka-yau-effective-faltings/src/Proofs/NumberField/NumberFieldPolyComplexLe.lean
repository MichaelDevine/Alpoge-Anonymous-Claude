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

namespace AuxNs6726

theorem aux_le_lem_1530 (G G' : ℕ → ℕ) (hL : Lift G G') {g d : ℕ} (aux_sym_4448 : d ≤ g)
    (hd : 3 ≤ d) :
    aux_sym_8728 d * aux_sym_8728 d ^ (d - 2) * (G g : ℝ) ≤ G' g := by
  obtain ⟨⟨hmono, h_step_47766⟩, hlift⟩ := hL
  have hinf : ∀ b, b ≤ G b := fun b =>
    le_trans (le_trans (by omega : b ≤ b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h_step_47766 b)
  have h2 : G (G g) ≤ G' g := by
    have hm := hmono.monotone_iterate_of_le_map (hinf g)
    have h_step_20262 : G^[2] g ≤ G^[99] g := hm (by norm_num)
    exact le_trans h_step_20262 (hlift g)
  set a := G g with h_step_39045
  have ha : (g + 2) ^ (g + 2) ≤ a := h_step_47766 g
  have aux_sym_4200 : (d + 2) ^ 3 * (d - 1) ≤ a + 1 :=
    calc (d + 2) ^ 3 * (d - 1) ≤ (d + 2) ^ 3 * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a + 1 := le_trans ha (Nat.le_succ a)
  have aux_sym_1276 : 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ G' g :=
    calc 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ 2 ^ (a + 1) * (a + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) aux_sym_4200) (by omega)
      _ ≤ (a + 2) ^ (a + 1) * (a + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 2) ^ (a + 2) := by ring
      _ ≤ G a := h_step_47766 a
      _ ≤ G' g := h2
  have h_step_38824 : aux_sym_8728 d * aux_sym_8728 d ^ (d - 2) = (2 : ℝ) ^ ((d + 2) ^ 3 * (d - 1)) := by
    unfold aux_sym_8728
    rw [← pow_succ', ← pow_mul, show d - 2 + 1 = d - 1 by omega]
  rw [h_step_38824]
  exact_mod_cast aux_sym_1276

end AuxNs6726

open AuxNs6726 in
theorem AuxNs6726 : auxDef_7829 := by
  intro hsize h_step_26035 G G' hL hw g d aux_sym_4448 hd f hf hD x y V hxy hV hV0
  have hw' := hw g d aux_sym_4448
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := aux_sym_5167.aux_sym_7962.aux_sym_279.AuxNs5003.aux_lem_19611 f d hf
  obtain ⟨h_step_6413, p, β, hg, hgl, h_step_234, hβ, h_step_44770⟩ :=
    aux_sym_5167.aux_sym_7962.aux_sym_279.AuxNs3015 aux_sym_5167.aux_sym_7962.aux_sym_279.AuxNs3056
      f d x y V α hf hα hxy hV hV0
  have aux_sym_8036 : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_step_6413, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := h_step_26035 d (by omega) α x y aux_sym_8036
  obtain ⟨-, hdisc⟩ := aux_sym_5167.aux_sym_7962.aux_sym_279.AuxNs3056 ℤ ℂ f d α aux_sym_706 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_step_45036
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_step_45036]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨-, -, hM, -⟩ := hsize d f aux_sym_706 hf
  have hM' := hM α hα
  have h_step_29693 : p.discr ≠ 0 := h_step_234 ▸ hD
  have hdiam := (hw' p hg h_step_29693 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_step_234] at hdiam
  rw [← h_step_44770 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_step_6413
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_step_2211
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have aux_sym_2099 : min |(f.discr : ℝ)| (aux_sym_6549 f.discr * s) = s * min (aux_sym_6549 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_step_2211, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (aux_sym_6549 _) s]
  rw [aux_sym_2099] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set aux_sym_3340 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set aux_sym_9070 := ‖β a - β b‖
  set ε : ℝ := 1 / ((g : ℝ) + 1) with h_step_14735
  set aux_sym_9577 : ℝ := aux_sym_8728 d * aux_sym_8728 d ^ (d - 2) * (G g : ℝ) with hB0
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ aux_sym_3340 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have h_step_32201 : 0 ≤ aux_sym_8728 d := by unfold aux_sym_8728; positivity
  have aux_sym_1538 : d - 1 = (d - 2) + 1 := by omega
  have h_step_36833 : 0 ≤ aux_sym_7962.size f := Nat.cast_nonneg _
  have key : s * H ^ (d - 2) ≤ s * (aux_sym_9577 * aux_sym_6549 V * min (aux_sym_6549 f.discr) s *
      aux_sym_7962.size f ^ (d - 2) * aux_sym_6549 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (aux_sym_8728 d * aux_sym_3340 ^ (d - 2) * Lp * aux_sym_9070) := by gcongr
      _ = aux_sym_8728 d * (A * aux_sym_3340) ^ (d - 2) * ((A * Lp) * aux_sym_9070) := by rw [aux_sym_1538]; ring
      _ ≤ aux_sym_8728 d * (aux_sym_8728 d * aux_sym_7962.size f) ^ (d - 2) * (|(V : ℝ)| * aux_sym_9070) := by
          rw [← hVn]; gcongr
      _ ≤ aux_sym_8728 d * (aux_sym_8728 d * aux_sym_7962.size f) ^ (d - 2) *
          ((G g : ℝ) * aux_sym_6549 V * (s * min (aux_sym_6549 f.discr) s) * aux_sym_6549 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by rw [hB0]; ring
  have hfin := le_of_mul_le_mul_left key hs0
  have h_step_3470 : ∀ m : ℤ, 0 ≤ aux_sym_6549 m := fun m => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  have hR : 0 ≤ aux_sym_6549 V * min (aux_sym_6549 f.discr) s * aux_sym_7962.size f ^ (d - 2) *
      aux_sym_6549 (V * f.discr) ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (h_step_3470 V) (le_min (h_step_3470 _) hs0.le))
      (pow_nonneg h_step_36833 _)) (Real.rpow_nonneg (h_step_3470 _) _)
  calc H ^ (d - 2) ≤ aux_sym_9577 * (aux_sym_6549 V * min (aux_sym_6549 f.discr) s * aux_sym_7962.size f ^ (d - 2) *
        aux_sym_6549 (V * f.discr) ^ ε) := hfin.trans_eq (by ring)
    _ ≤ (G' g : ℝ) * (aux_sym_6549 V * min (aux_sym_6549 f.discr) s * aux_sym_7962.size f ^ (d - 2) *
        aux_sym_6549 (V * f.discr) ^ ε) := mul_le_mul_of_nonneg_right (aux_le_lem_1530 G G' hL aux_sym_4448 hd) hR
    _ = _ := by ring

end aux_sym_5167.aux_sym_7962.AuxNs2938
