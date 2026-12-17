module

public import Proofs.NumberField.NumberFieldPolyFinrank25
import Proofs.NumberField.NumberFieldValuationPolyLe12
import Proofs.NumberField.NumberFieldValuationPolyLe15
import Proofs.NumberField.NumberFieldPlaceFinrankLe65
import Proofs.NumberField.NumberFieldFinrankIdealMem6
import Proofs.Polynomial.PolyFinset3
import Proofs.NumberField.NumberFieldFinrankLog34
import Proofs.NumberField.NumberFieldFinrankFinset6

@[expose] public section

namespace AuxNs3019.AuxNs1893

open NumberField Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

private theorem aeval_ne_zero_of_number_field_poly_lem {F : Type} [Field F] [NumberField F] {p : ℤ[X]}
    {x : F} {J : ℕ} (hx : aeval x p = 0) (hp : ∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0) :
    aeval x (polyFinsetProdDef_9 J) ≠ 0 := by
  simp only [polyFinsetProdDef_9, map_prod, map_sub, aeval_X, map_natCast]
  refine Finset.prod_ne_zero_iff.mpr fun i hi h => hp i (Finset.mem_range.mp hi) ?_
  rw [sub_eq_zero] at h
  rw [h, aeval_def, eval₂_at_natCast, eq_intCast, Int.cast_eq_zero] at hx
  exact_mod_cast hx

private theorem log_sum_le_lem_75 {g J : ℕ} (aux_sym_5952 : J ≤ g) :
    ∑ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) * (g + 1) := by
  have hJ' : (J : ℝ) ≤ g := by exact_mod_cast aux_sym_5952
  have h_step_12338 : ∀ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) + 1 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast (Finset.mem_range.mp hi).trans_le aux_sym_5952
    have h₁ := Real.log_le_sub_one_of_pos (x := (i : ℝ) + 1) (by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
    linarith
  refine (Finset.sum_le_sum h_step_12338).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr

private theorem aux_le_lem_5120 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G g + g * (g + 1) ≤ G' g := by
  have h₀ : g ≤ G^[0] g := le_rfl
  have h₁ : G g ≤ G^[1] g := hG.1.aux_le_lem_6 h₀
  have h₂ : g * G g ≤ G^[2] g := hG.1.aux_sym_351 (hG.1.up h₀ (Nat.zero_le 1)) h₁
  have h₃ : G g + g * G g ≤ G^[3] g := hG.1.aux_sym_266 (hG.1.up h₁ (by norm_num)) h₂
  have h₄ : g * (g + 1) ≤ g * G g := Nat.mul_le_mul_left _ (hG.1.aux_sym_117 g)
  exact hG.le (i := 3) (by omega) (by norm_num)

theorem aux_lem_31288 : auxDef_1442 := by
  intro G G' hG h_step_49374 g J F _ _ hd aux_sym_5952 p x D hD hdvd hx hp
  have h_step_39849 := h_step_49374 g (finrank ℚ F) J hd aux_sym_5952 F rfl x
    (aeval_ne_zero_of_number_field_poly_lem hx fun i hi => (hp i hi).1)
  rw [(aux_lem_1452 J).2] at h_step_39849
  have h_step_40890 := AuxNs3808.aux_lem_7230 aux_lem_20332
    aux_lem_28570 AuxNs3808.aux_lem_19487 F p x J D hD hdvd hx hp
  have hsum : ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2 ≤
      ∑ i ∈ Finset.range J, (ht x / 2 + (Real.log (i + 1) + Real.log 2) / 2) :=
    Finset.sum_le_sum fun i _ => by
      linarith [aux_lem_9463 F x i, aux_lem_26749 F i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hC : ((G g : ℕ) : ℝ) + g * (g + 1) ≤ G' g := by exact_mod_cast aux_le_lem_5120 hG g
  have aux_sym_5417 := log_sum_le_lem_75 (g := g) aux_sym_5952
  linarith

end AuxNs3019.AuxNs1893
