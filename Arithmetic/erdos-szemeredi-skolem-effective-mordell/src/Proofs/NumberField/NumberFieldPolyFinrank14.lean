import Proofs.Polynomial.PolyMatrixDetLe7
import Proofs.NumberField.NumberFieldPolyFinrankLe17
import Proofs.NumberField.NumberFieldPolyLogLe5

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

def auxDef_2805 (s D₀ E : ℕ) : ℕ :=
  (2 * auxDef_7611 s D₀) ^ s * ((auxDef_13713 s D₀ + 1) * E)

def auxDef_5457 (s m D₀ E h : ℕ) : ℕ :=
  auxDef_10904 (auxDef_2805 s D₀ E) (auxDef_6472 ((2 * auxDef_7611 s D₀) ^ s)
    (auxDef_13713 s D₀) (auxDef_1522 s m D₀ (auxDef_233 E h (auxDef_2805 s D₀ E))))

def auxDef_918 (d s m D₀ E h : ℕ) : ℕ :=
  (auxDef_2805 s D₀ E + 1) * 3 ^ (2 * d * auxDef_5457 s m D₀ E h)

theorem complex_eval_ne_zero_of_number_field_lem {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {s m : ℕ} (D₀ E h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (aux_sym_8921 : ∀ i, (c i).natDegree ≤ E)
    (hh : ∀ i l, numberFieldDef_78 ((c i).coeff l) ≤ h) {x : ℝ}
    (hx : (auxDef_918 (Module.finrank ℚ K) s m D₀ E h : ℝ) < x) :
    (polyDef_55 D₀ c e).eval₂ σ (x : ℂ) ≠ 0 := by
  have hn : (polyDef_55 D₀ c e).natDegree ≤ auxDef_2805 s D₀ E :=
    poly_le_lem_156 D₀ E c e aux_sym_8921
  have aux_sym_1515 : ∀ j ≤ auxDef_2805 s D₀ E, numberFieldDef_78 ((polyDef_55 D₀ c e).eval (j : K)) ≤
      (auxDef_6472 ((2 * auxDef_7611 s D₀) ^ s) (auxDef_13713 s D₀)
        (auxDef_1522 s m D₀ (auxDef_233 E h (auxDef_2805 s D₀ E))) : ℕ) := fun j hj =>
    eval_le_of_number_field_poly_lem_2 D₀ _ c e he (j : K) fun i =>
      eval_le_of_number_field_poly_lem (aux_sym_8921 i) (hh i) hj
  have hcoeff : ∀ t, numberFieldDef_78 ((polyDef_55 D₀ c e).coeff t) ≤
      (auxDef_5457 s m D₀ E h : ℕ) := fun t => coeff_le_of_number_field_poly_lem_4 hn aux_sym_1515 t
  refine complex_eval_ne_zero_of_number_field_lem_2 σ (ne_zero_of_poly_lem_28 D₀ c e) hcoeff (lt_of_le_of_lt ?_ hx)
  unfold auxDef_918
  push_cast
  gcongr

end aux_sym_5167.AuxNs191.AuxNs80
