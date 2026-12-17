module
public import Proofs.Galois.GaloisIntermediateFieldNumberField8
public import Proofs.General.AuxLemmas656

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open NumberField IsDedekindDomain Module AlgebraicGeometry Height

def logDef_46 (D : ℕ) : ℝ :=
  2 * Real.log D.factorial

def intermediateFieldNumberFieldFinrankDef_9 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → AuxNs2997 w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ auxDef_3661 K S + C D d

def intermediateFieldNumberFieldMatrixDef_9 (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AuxNs6036 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.aux_decl_252 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.algHomDef_122 w) →
        AuxNs6036.complex_deriv_aux t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : aux_sym_10374 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ AuxNs1421 τ ∧ ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          matrixRingHomComplexDef_6 u τ N R ∧
          ∀ w ∉ S, (((D g M d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → AuxNs2997 w L

def intermediateFieldNumberFieldMatrixDef_2 (M₀ : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ 8 ∣ M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AuxNs6036 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.aux_decl_252 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.algHomDef_122 w) →
        AuxNs6036.complex_deriv_aux t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : aux_sym_10374 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        AuxNs1421 τ ∧ ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          matrixRingHomComplexDef_6 u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + 1 / (n + 1 : ℝ)) * auxDef_3661 K S + C g n M d

def finsetSumDef_135 (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (aux_sym_2857 : ℕ → ℕ → ℝ)
    (g n M d : ℕ) : ℝ :=
  (8 * g + 1 / (n + 1 : ℝ)) * aux_sym_2857 (D g M d) d +
    ∑ k ∈ Finset.range (D g M d + 1), (C₁ (8 * g) n M k : ℝ)

def auxDef_8094 : Prop :=
  intermediateFieldNumberFieldFinrankDef_9 fun D _ => logDef_46 D

def auxDef_10991 : Prop :=
  ∀ (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (aux_sym_2857 : ℕ → ℕ → ℝ),
    numberFieldMatrixFinrankDef_7 M₁ C₁ → intermediateFieldNumberFieldMatrixDef_9 D → intermediateFieldNumberFieldFinrankDef_9 aux_sym_2857 →
      intermediateFieldNumberFieldMatrixDef_2 (fun g n => 8 * M₁ (8 * g) n) D (finsetSumDef_135 C₁ D aux_sym_2857)

theorem aux_lem_25949 {M₀ : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : intermediateFieldNumberFieldMatrixDef_2 M₀ D C) : intermediateFieldNumberFieldMatrixDef_4 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h_step_21241, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, h_step_21241, fun M hM hdvd d => ⟨D g M d, C g n M d, ?_⟩⟩
  intro K _ X S σ U t u hK hX h_step_52168 aux_sym_4200
  obtain ⟨L, _, _, i, τ, y, N, R, hτ, hy, h_step_6363, hfac, hb⟩ :=
    h' M hM hdvd d K X S σ U t u hK hX h_step_52168 aux_sym_4200
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_step_6363, hfac, hb.trans ?_⟩
  have hw : 0 ≤ auxDef_3661 K S := by
    unfold auxDef_3661
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) ?_)
      (Nat.cast_nonneg _)
    exact log_le_lem_384 K
  have : (8 * g + 1 / (n + 1 : ℝ)) ≤ 8 * g + ε := by linarith
  nlinarith

theorem aux_lem_1048 {C : ℕ → ℕ → ℝ} (h : intermediateFieldNumberFieldFinrankDef_9 C) :
    intermediateFieldNumberFieldFinrankDef_40 :=
  fun D d => ⟨C D d, fun K L _ _ hKL hK hL S hS => h D d K L hKL hK hL S hS⟩

theorem aux_lem_27161 {D : ℕ → ℕ → ℕ → ℕ} (h : intermediateFieldNumberFieldMatrixDef_9 D) :
    intermediateFieldNumberFieldMatrixDef_3 :=
  fun g M hM h_step_21241 d => ⟨D g M d, fun K _ X S σ U t u hK hX h_step_52168 aux_sym_4200 =>
    h g M hM h_step_21241 d K X S σ U t u hK hX h_step_52168 aux_sym_4200⟩

theorem aux_lem_29920 (hS : auxDef_10991)
    (hR : auxDef_8094) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : numberFieldMatrixFinrankDef_7 M₁ C₁) (hA : intermediateFieldNumberFieldMatrixDef_9 D) :
    intermediateFieldNumberFieldMatrixDef_2 (fun g n => 8 * M₁ (8 * g) n) D
      (finsetSumDef_135 C₁ D fun D _ => logDef_46 D) :=
  hS M₁ C₁ D _ hθ hA hR

end aux_sym_5167.aux_sym_6953.AuxNs6654
