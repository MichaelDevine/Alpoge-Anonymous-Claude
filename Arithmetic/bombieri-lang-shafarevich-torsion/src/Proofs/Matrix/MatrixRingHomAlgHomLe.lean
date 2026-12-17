module
public import Proofs.Derivation.DerivationMatrixDet23
public import Proofs.Matrix.MatrixComplexNorm4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem norm_le_lem_288 {c C C' : ℝ} {D D' : ℕ} {F : aux_sym_765 g}
    (h : ∀ x : aux_sym_1936 g, AuxNs1503 c (matrixDef_67 x.1) → ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D)
    (hC : C ≤ C') (hC' : 0 ≤ C') (hD : D ≤ D') :
    ∀ x : aux_sym_1936 g, AuxNs1503 c (matrixDef_67 x.1) → ‖F.1 x‖ ≤ C' * (1 + ‖x.1 none‖) ^ D' := by
  intro x hx
  have h1 : (1 : ℝ) ≤ 1 + ‖x.1 none‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (0 : ℝ) ≤ (1 + ‖x.1 none‖) ^ D := by positivity
  calc ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := h x hx
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D := mul_le_mul_of_nonneg_right hC hp
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hD) hC'

private theorem alg_hom_complex_eq_lem_29 (r : ℚ) (x : aux_sym_1936 g) :
    (algebraMap ℚ (aux_sym_765 g) r).1 x = (r : ℂ) := by
  have h : algebraMap ℚ (aux_sym_765 g) = (algebraMap ℂ (aux_sym_765 g)).comp (algebraMap ℚ ℂ) :=
    RingHom.ext_rat _ _
  rw [h]
  rfl

private theorem complex_eq_of_multiset_lem (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) (x : aux_sym_1936 g) :
    (multisetDef_2 s M c).1 x = matrixComplexMultisetDef_5 s (matrixDef_67 x.1) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  show matrixComplexMultisetDef_6 s M (matrixDef_67 x.1) 0 c = _
  unfold matrixComplexMultisetDef_6
  congr 1
  funext j
  push_cast
  simp

theorem norm_le_lem_216 {M : ℕ} {F : aux_sym_765 g} (hF : F ∈ algHomSubalgebraComplexDef g M) {c : ℝ}
    (hc : 0 < c) : ∃ (C : ℝ) (D : ℕ), ∀ x : aux_sym_1936 g, AuxNs1503 c (matrixDef_67 x.1) →
      ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := by
  unfold algHomSubalgebraComplexDef at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · refine ⟨‖auxDef_11426 M‖, 0, fun x _ => ?_⟩
      have h : (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)).1 x = auxDef_11426 M := rfl
      rw [h, pow_zero, mul_one]
    · refine ⟨1, 1, fun x _ => ?_⟩
      have h : (auxDef_13853 g).1 x = x.1 none := rfl
      rw [h, pow_one, one_mul]
      linarith
    · obtain ⟨C, hC⟩ := matrix_complex_le_of_multiset_lem p.1 hc
      refine ⟨C, 0, fun x hx => ?_⟩
      rw [complex_eq_of_multiset_lem, pow_zero, mul_one]
      exact hC _ hx _ _
  | algebraMap r =>
    refine ⟨‖(r : ℂ)‖, 0, fun x _ => ?_⟩
    rw [alg_hom_complex_eq_lem_29, pow_zero, mul_one]
  | add F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    have h₁' := norm_le_lem_288 h₁ (le_max_left C₁ 0) (le_max_right C₁ 0) (le_max_left D₁ D₂)
    have h₂' := norm_le_lem_288 h₂ (le_max_left C₂ 0) (le_max_right C₂ 0) (le_max_right D₁ D₂)
    refine ⟨max C₁ 0 + max C₂ 0, max D₁ D₂, fun x hx => ?_⟩
    have h : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [h, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁' x hx) (h₂' x hx))
  | mul F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    refine ⟨C₁ * C₂, D₁ + D₂, fun x hx => ?_⟩
    have h : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [h, norm_mul, pow_add]
    calc ‖F.1 x‖ * ‖G.1 x‖ ≤ (C₁ * (1 + ‖x.1 none‖) ^ D₁) * (C₂ * (1 + ‖x.1 none‖) ^ D₂) :=
          mul_le_mul (h₁ x hx) (h₂ x hx) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x hx))
      _ = C₁ * C₂ * ((1 + ‖x.1 none‖) ^ D₁ * (1 + ‖x.1 none‖) ^ D₂) := by ring

end aux_sym_5167.aux_sym_6953
