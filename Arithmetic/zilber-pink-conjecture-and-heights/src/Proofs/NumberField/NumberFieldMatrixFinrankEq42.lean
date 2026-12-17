module
public import Proofs.NumberField.NumberFieldMatrixLogNeZero2
public import Proofs.Measure.MeasureNumberFieldPlace17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem norm_ennreal_eq_lem_2 (hb : ∀ j, b j = (ω j : L)) (deg : AuxNs273 A) (ℓ : Nat.Primes) (S : aux_sym_6979.W.M.Sub κ)
    (hS : aux_sym_6979.W.AuxNs457 S) (a : 𝓞 L) (ha : a ≠ 0) :
    aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3844.aux_sym_6360 S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have h_step_4637 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ aux_sym_3844.aux_sym_6360 S := aux_sym_3844.aux_le_lem_9167 S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have h_step_21006 : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := aux_sym_6979.number_field_matrix_ne_zero_lem_3 ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ x S).toReal with h_step_8569
  have hχ : AuxNs3767 χ := by
    intro x y hx hy
    simp only [h_step_8569]
    rw [aux_sym_6979.aux_eq_lem_15470 ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (aux_sym_6979.aux_ne_lem_108 ω hb ℓ x hx S) (aux_sym_6979.aux_ne_lem_108 ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg h_step_4637.le ENNReal.toReal_nonneg
  have aux_sym_10764 : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * aux_sym_3844.aux_sym_6360 S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.AuxNs457 (aux_sym_6979.e κ S) := aux_sym_6979.aux_sym_10175 S hS
    have hs := deg.summable (aux_decl_305 ω (x • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) hw
    have hsum := A.log_of_matrix_lem hs
    have hle : Real.log (ℓ : ℕ) * A.aux_sym_9836 ℓ (aux_decl_305 ω (x • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) ≤
        A.aux_sym_358 (aux_decl_305 ω (x • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.eq_of_matrix_lem_838]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.aux_sym_9836 ℓ (aux_decl_305 ω (x • (1 : Matrix κ κ (𝓞 L)))) (aux_sym_6979.e κ S) := by
      simp only [h_step_8569]; rw [A.eq_of_matrix_lem_838]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * aux_sym_3844.aux_sym_6360 S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [h_step_8569]
    rw [aux_sym_6979.ennreal_card_lem ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.finrank_norm_ne_zero_of_prime_lem (ℓ := (ℓ : ℕ)) hnn aux_sym_10764 hint a ha
  simp only [h_step_8569] at key
  rw [hd] at key
  have hT : (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * aux_sym_3844.aux_sym_6360 S := by
    have h2 : Real.log (ℓ : ℕ) * (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * aux_sym_3844.aux_sym_6360 S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ h_step_4637.ne' h2
  rw [← ENNReal.ofReal_toReal (aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end AuxNs3692

end aux_sym_9833.Field
