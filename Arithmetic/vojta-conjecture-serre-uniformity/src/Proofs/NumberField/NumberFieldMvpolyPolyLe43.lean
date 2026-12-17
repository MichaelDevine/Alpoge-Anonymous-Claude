import Proofs.NumberField.NumberFieldPlaceMvpoly23
import Proofs.NumberField.NumberFieldFinrankExpLe2

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349

section
variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_3525 (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_3711 (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : 0 ≤ numberFieldDef_65 G α β lam := by
  have hP0 : ∀ {σ : Type} (P : MvPolynomial σ F), 0 ≤ mvpolyCoeffSumDef P := fun P =>
    Finset.sum_nonneg fun _ _ => aux_le_lem_3525 _
  have h_step_41509 : 0 ≤ coeffSumDef G := Finset.sum_nonneg fun _ _ => hP0 _
  unfold numberFieldDef_65
  linarith [aux_le_lem_3525 α, aux_le_lem_3525 β, hP0 lam]

end

theorem aux_lem_29619 : auxDef_1398 := by
  intro B hT hB a N d F _ _ _ G α β lam h_step_10988 s t hs
  have h1 := hB a N F G α β lam h_step_10988 s t hs
  have h2 := hT (B a N) F
  have h0 := aux_le_lem_3711 G α β lam
  have hA : (B a N : ℝ) ≤ ((9 * B a N * (B a N).factorial : ℕ) : ℝ) := by
    have : B a N ≤ 9 * B a N * (B a N).factorial := by
      have := (B a N).factorial_pos
      nlinarith
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_right hA h0
  unfold numberFieldDef_65 at h1 h3
  linarith

end aux_sym_5167.aux_sym_10058
