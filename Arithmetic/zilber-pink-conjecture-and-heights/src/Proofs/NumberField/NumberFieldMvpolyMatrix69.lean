module
public import Proofs.Integration.IntegralIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module

def numberFieldMatrixFinrankDef_7 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
        2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d

def computableDef_2 : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      numberFieldMatrixFinrankDef_7 M₀ C

def numberFieldMvpolyMatrixDef_9 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          m.ringHomComplexLogDef ≤
            (((g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d : ℝ) : EReal)

def computableDef_98 : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      numberFieldMvpolyMatrixDef_9 M₀ C

def auxDef_11085 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M →
    finrankDef_4 g M ((auxDef_4242 g : ℝ) - 1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

def auxDef_11753 (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → ∀ n : ℕ,
    numberFieldLogDef_13 g M (1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

theorem aux_lem_32174 {M₀ : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : numberFieldMatrixFinrankDef_7 M₀ C) :
    numberFieldMatrixFinrankDef_14 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, fun M hM hdvd d => ⟨C g n M d, fun τ hτ L _ _ i y hd hy => ?_⟩⟩
  have key := h' M hM hdvd d τ hτ L i y hd hy
  have hD : 0 ≤ Real.log |(discr L : ℝ)| := log_le_lem_384 L
  have : (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| ≤ (g + ε) * Real.log |(discr L : ℝ)| :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  linarith

theorem aux_lem_13608 (h : computableDef_2) : numberFieldMatrixFinrankDef_14 := by
  obtain ⟨M₀, C, -, -, hC⟩ := h
  exact aux_lem_32174 hC

end aux_sym_5167.aux_sym_6953
