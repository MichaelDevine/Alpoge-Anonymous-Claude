module
public import Proofs.NumberField.NumberFieldDerivationMvpoly52
import Proofs.NumberField.NumberFieldPlacePolyLe18
import Proofs.NumberField.NumberFieldPolyRingHom8
import Proofs.NumberField.NumberFieldPlacePoly25

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private lemma aux_lem_29059 (x y : ℤ) (i : Fin 4) :
    auxDef_12191 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) := by
  fin_cases i <;> simp [auxDef_12191]

private lemma of_poly_lem_146 (n : ℕ) (φ : ℤ[X]) (x y : ℤ)
    (h_step_23270 : ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0) (i : Fin 4) :
    matrixDetDef_2 (auxDef_12191 x y) (polyDef_117 n φ x y)
        (fun _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      1 / ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) *
        ![((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((aux_sym_530 (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((aux_sym_530 (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] i := by
  fin_cases i <;> simp [matrixDetDef_2, Matrix.det_unique, auxDef_12191, polyDef_117] at h_step_23270 ⊢ <;> field_simp

theorem log_le_of_poly_lem_5 {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y R : ℤ} {B E : ℝ} (hm : m ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (heq : aux_sym_530 n φ x y = m)
    (h_step_23270 : aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y ≠ 0) (hR : R ≠ 0)
    (aux_sym_2075 : ∀ q : ℤ, q ∣ aux_sym_530 (n - 1) (derivative φ) x y → q ∣ aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y → q ∣ R)
    (h_step_31858 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |((aux_sym_530 (n - 1) (derivative φ) x y : ℤ) : ℝ)|
      |((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℝ)|)
    (h_step_41736 : numberFieldDef_32 (polyCoeffDef_15 n φ m) (auxDef_12191 x y) (polyDef_117 n φ x y) E) :
    ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤ E := by
  classical
  have h_step_15736 : x * aux_sym_530 (n - 1) (derivative φ) x y + y * aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y =
      (n : ℤ) * m := by
    rw [of_poly_lem_56 hn, heq]
  obtain ⟨a, b, ha, hb, hunit, hle⟩ := place_log_ne_zero_lem hn hx hy hR h_step_15736 aux_sym_2075 h_step_31858
  have h_step_35086 : ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h_step_23270
  have hc : 1 / ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := one_div_ne_zero h_step_35086
  have aux_sym_5952 := h_step_41736 (fun v _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (a v))
    (fun w _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))
    (fun v => by rw [of_poly_lem_146 n φ x y h_step_35086]; exact mul_ne_zero hc (ha v))
    (fun w => by rw [of_poly_lem_146 n φ x y h_step_35086]; exact mul_ne_zero hc (hb w))
  have hfin : ∀ w : FinitePlace ℚ, ¬ ((∀ j, polyCoeffDef_15 n φ m j ≠ 0 → w (polyCoeffDef_15 n φ m j) = 1) ∧
      ∃ _ : Unit, w (auxDef_12191 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))) ≠ 1) := by
    rintro w ⟨aux_sym_3246, -, hs⟩
    apply hs
    rw [aux_lem_29059]
    refine hunit w ?_
    have hm1 : w (m : ℚ) = 1 := by simpa [polyCoeffDef_15] using aux_sym_3246 (.inr 0) (by simpa [polyCoeffDef_15] using hm)
    have hn1 : w (n : ℚ) = 1 := by
      simpa [polyCoeffDef_15] using aux_sym_3246 (.inr 1) (by simp [polyCoeffDef_15]; omega)
    push_cast
    rw [map_mul, hn1, hm1, one_mul]
  simp only [hfin, of_poly_lem_146 n φ x y h_step_35086, ite_false, sub_zero] at aux_sym_5952
  have hrange : (Set.range fun w : FinitePlace ℚ => ![((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((aux_sym_530 (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((aux_sym_530 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((aux_sym_530 (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] (b w)).Finite :=
    (Set.finite_range _).subset (by rintro _ ⟨w, rfl⟩; exact ⟨b w, rfl⟩)
  have hsum := eq_of_number_field_place_lem_6 hc _ _ ha hb hrange
  rw [aux_decl_767, Module.finrank_self, Nat.cast_one, div_one] at hsum
  linarith

end AuxNs3019.Integral
