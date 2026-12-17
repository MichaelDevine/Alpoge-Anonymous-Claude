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

namespace AuxNs5933

theorem aux_sym_582 {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) : ∀ k b, b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (aux_sym_582 hG k b).trans (hG _)

theorem aux_le_lem_449 {G G' : ℕ → ℕ} (hL : Lift G G') {g g' : ℕ} (hg' : g' ≤ G g) :
    2 * G g' ≤ G' g := by
  obtain ⟨⟨hmono, aux_sym_5406⟩, aux_sym_6565⟩ := hL
  have hG : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [aux_sym_5406 b]
  have aux_sym_4939 : ∀ b, b ≤ G b := fun b => by linarith [hG b]
  have h3 : 2 * G g' ≤ G^[3] g := by
    have : G g' ≤ G (G g) := hmono hg'
    show 2 * G g' ≤ G (G (G g))
    linarith [hG (G (G g))]
  have h_step_46925 : G^[3] g ≤ G^[99] g := by
    have : G^[99] g = G^[96] (G^[3] g) := by rw [← Function.iterate_add_apply]
    rw [this]
    exact aux_sym_582 aux_sym_4939 96 _
  exact h3.trans (h_step_46925.trans (aux_sym_6565 g))

theorem aux_le_lem_68 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g d : ℕ} (hd : 4 ≤ d) (aux_sym_4448 : d ≤ g) :
    d ^ 2 * (g + 1) ≤ G g := by
  have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : d ^ 2 * (g + 1) ≤ (g + 2) ^ 3 := by
    have : d ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left aux_sym_4448 2
    nlinarith
  exact h2.trans (h1.trans (hG.2 g))

theorem aux_sym_2842 {D Gg M x y S B₀ : ℝ} (h_step_12838 : 4 ≤ D) (h_step_5815 : D ≤ Gg) (hM : 0 < M)
    (hK : D + 1 ≤ M * (D - 2)) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + 1 / (D ^ 2 * (Gg + 1) + 1)) * (S + y) + B₀)
    (hyx : y ≤ D / (M * (D - 2)) * x) :
    x - y ≤ (1 + 1 / (Gg + 1)) * S + 2 * |B₀| := by
  set e : ℝ := 1 / (D ^ 2 * (Gg + 1) + 1) with h_step_49467
  have h_step_41509 : 0 ≤ Gg := by linarith
  have h_step_1284 : 0 < e := by rw [h_step_49467]; positivity
  have hX : e * (D ^ 2 * (Gg + 1) + 1) = 1 := by
    rw [h_step_49467, one_div, inv_mul_cancel₀ (by positivity)]
  have aux_sym_5488 : (0 : ℝ) < D - 2 := by linarith
  set c : ℝ := D / (M * (D - 2)) with h_step_12036
  have h_step_30515 : 0 < M * (D - 2) := by positivity
  have h_step_55273 : c * (M * (D - 2)) = D := by rw [h_step_12036]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have h_step_36264 : c * (D + 1) ≤ D := by linarith [mul_le_mul_of_nonneg_left hK hc0]
  set t : ℝ := 1 - c with h_step_26333
  have h_step_13995 : 1 ≤ (D + 1) * t := by rw [h_step_26333]; nlinarith
  have ht : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have aux_sym_799 : t ≤ 1 := by linarith
  set μ : ℝ := 4 * e / t with h_step_19596
  have hμ0 : 0 < μ := by positivity
  have h5 : 5 * (D + 1) ≤ D ^ 2 * (Gg + 1) + 1 := by nlinarith
  have h_step_51153 : 4 * e * (D + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h5 h_step_1284.le]
  have hμt : μ ≤ 4 * e * (D + 1) := by
    rw [h_step_19596, div_le_iff₀ ht]
    nlinarith
  have hμ1 : μ ≤ 1 := hμt.trans h_step_51153
  have h_step_44720 : 7 * μ / 12 ≤ 1 / (Gg + 1) := by
    have h1 : 7 * μ / 12 ≤ 7 * (e * (D + 1)) / 3 := by linarith
    refine h1.trans ?_
    have h7 : 7 * (D + 1) ≤ 3 * D ^ 2 := by nlinarith
    have hP : 7 * (D + 1) * (Gg + 1) ≤ 3 * (D ^ 2 * (Gg + 1) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ Gg + 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP h_step_1284.le]
  have he_eq : e = μ * t / 4 := by rw [h_step_19596]; field_simp
  have key := AuxNs6255.AuxNs520.aux_sym_2842 ht aux_sym_799 (by rw [h_step_26333]; ring) he_eq hμ0 hμ1
    hy hS hx hyx
  have hfin : (1 + 7 * μ / 12) * S ≤ (1 + 1 / (Gg + 1)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

end AuxNs5933

theorem AuxNs5933 : auxDef_14253 := by
  intro hCB aux_sym_7773 G G' h_step_51950 hDiv g d aux_sym_4448 m h_step_23904 hdm
  have h_step_44035 : 4 ≤ d := by
    rcases (by omega : d ≤ 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h
    · have h' : d - 2 = 0 := by omega
      rw [h'] at hdm
      simp at hdm
    · subst h
      have := Nat.le_of_dvd (by norm_num) h_step_23904
      norm_num at hdm
      omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have h_step_56180 : 3 ≤ d := by omega
  have hg' : d ^ 2 * (g + 1) ≤ G g := AuxNs5933.aux_le_lem_68 h_step_51950.1 h_step_44035 aux_sym_4448
  have hconst := AuxNs5933.aux_le_lem_449 h_step_51950 hg'
  have h_step_13757 : d ≤ d ^ 2 * (g + 1) := by nlinarith
  have hgg' : g ≤ d ^ 2 * (g + 1) :=
    (Nat.le_succ g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDiv' := hDiv (d ^ 2 * (g + 1)) d h_step_13757
  have h_step_47001 : (1 : ℝ) / (((d ^ 2 * (g + 1) : ℕ) : ℝ) + 1) =
      1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1) := by push_cast; ring
  rw [h_step_47001] at hDiv'
  have h_step_26306 : 2 * |(G (d ^ 2 * (g + 1)) : ℝ)| ≤ (G' g : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hconst
  have h_step_12838 : (4 : ℝ) ≤ d := by exact_mod_cast h_step_44035
  have h_step_5815 : (d : ℝ) ≤ g := by exact_mod_cast aux_sym_4448
  have aux_sym_5488 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have h_step_53201 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (d : ℝ) + 1 ≤ (m : ℝ) * ((d : ℝ) - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hdm)
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  have h_step_36879 := aux_sym_279.aux_lem_16388
  intro F E _ _ _ _ _ hr f α hinj aux_sym_5060
  have hD := hDiv' F E (hr.trans hgg') f α hinj aux_sym_5060
  have hL := aux_sym_7773 F E d m f α h_step_56180 h_step_23904 hinj aux_sym_5060
  obtain ⟨hiso, -, hk⟩ := hCB E d α h_step_56180 hinj
  have aux_sym_6142 : 0 ≤ aux_sym_2126 α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_step_36879.1 F {w | ¬placeMvpolyPolyDef m f w} {w | ¬placeMvpolyPolyDef m f w}).1
  have h_step_47409 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have h_step_19088 : 0 ≤ (G' g : ℝ) := Nat.cast_nonneg _
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + 1 / ((g : ℝ) + 1)) *
        (primeSum_2 {w | ¬placeMvpolyPolyDef m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with h_step_51294
    set S : ℝ := primeSum_2 {w | ¬placeMvpolyPolyDef m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_step_25761
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ aux_sym_2126 α / m / n := by positivity
    have hx : diffHeight_2 α / n ≤ (1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1)) *
        (S + aux_sym_2126 α / m / n) + (G (d ^ 2 * (g + 1)) : ℝ) := by
      have : primeSum_2 {w | ¬AuxNs6688 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + aux_sym_2126 α / m / n := by rw [h_step_25761]; linarith
      have := mul_le_mul_of_nonneg_left this
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1))
      linarith
    have hyx : aux_sym_2126 α / m / n ≤ (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight_2 α / n) := by
      have h1 : aux_sym_2126 α ≤ d * diffHeight_2 α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ aux_sym_5488]; linarith
      have h2 : aux_sym_2126 α / m / n ≤ d * diffHeight_2 α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_step_53201.le) hn.le
      calc aux_sym_2126 α / m / n ≤ d * diffHeight_2 α / ((d : ℝ) - 2) / m / n := h2
        _ = (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight_2 α / n) := by field_simp
    have key := AuxNs5933.aux_sym_2842 h_step_12838 h_step_5815 h_step_53201 hK hy hS hx hyx
    rw [sub_div]
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs2938
