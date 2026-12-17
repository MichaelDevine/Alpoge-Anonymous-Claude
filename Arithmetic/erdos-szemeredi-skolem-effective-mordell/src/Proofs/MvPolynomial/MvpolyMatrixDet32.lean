module
public import Proofs.MvPolynomial.MvpolyPolyMatrix89

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

def AuxNs2031 {g : ℕ} (T : auxDef_8359 g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : auxDef_8359 g, (T p : ℝ) * x p.1.1 * x p.1.2

def sumDef_26 {g : ℕ} (T : auxDef_8359 g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def matrixDetComplexDef_64 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T → finsetDef_323 M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
          ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c)

def matrixDetComplexDef_53 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T → finsetDef_323 M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
          (∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c)) ∧
          ∀ f : Frame g M, auxDef_8630 M (matrixComplexDef_22 γ τ) f =
            h ^ auxDef_4242 g * (∏ s, ζ (f s)) * auxDef_8630 M τ (fun s => σ (f s))

def auxDef_7307 : Prop :=
  matrixDetComplexDef_64 → mvpolyMatrixComplexDef_2 → matrixComplexDef_187 → matrixDetComplexDef_61 →
    matrixComplexDef_13 → matrixDetComplexDef_53

def matrixDetComplexDef_76 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ((matrixComplexDef_22 γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(matrixComplexDef_19 γ τ).det‖ ^ 2

def finsetCardDef_12 : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (auxDef_8359 g → ℤ),
    (∀ T, AuxNs2031 T → (sumDef_26 T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def mvpolyMatrixComplexDef_23 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (aux_sym_10374 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (auxDef_8359 g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → AuxNs2031 T ∧ ρ * k ≤ sumDef_26 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
          HasSum (fun T : auxDef_8359 g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * matrixComplexDef_138 M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → eval (matrixComplexDef_138 M τ) G = 0

def mvpolyMatrixComplexDef_27 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (auxDef_1708 g M) k →
    (∀ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (auxDef_8359 g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → AuxNs2031 T ∧ ρ * k ≤ sumDef_26 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
          HasSum (fun T : auxDef_8359 g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * matrixComplexDef_138 M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * auxDef_8630 M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → aeval (aux_sym_2204 M τ) G = 0

def mvpolyMatrixLinIndepDef_4 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (aux_sym_10374 g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} =>
      eval (matrixComplexDef_138 M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def auxDef_9183 : Prop :=
  matrixDetComplexDef_57 → matrixComplexExpDef_8 → matrixDetComplexDef_50 → matrixComplexExpDef_21 →
    matrixDetSubgroupDef → matrixDetComplexDef_61 → matrixDetComplexDef_64

def auxDef_314 : Prop :=
  matrixDetComplexDef_53 → matrixDetComplexDef_61 → matrixDetComplexDef_76 → matrixDetSumDef_9 →
    matrixDetComplexDef_24 → matrixComplexDef_142 → mvpolyMatrixComplexDef_8 → mvpolyMatrixComplexDef_25 → matrixComplexDef_187 →
      mvpolyMatrixComplexDef_27

def auxDef_7700 : Prop := mvpolyMatrixComplexDef_27 → mvpolyMatrixComplexDef_23

def auxDef_2233 : Prop :=
  mvpolyMatrixLinearMapDef_2 → finsetCardDef_12 → mvpolyMatrixComplexDef_27 → mvpolyMatrixLinIndepDef_3

def auxDef_12099 : Prop :=
  mvpolyMatrixLinearMapDef_2 → finsetCardDef_12 → mvpolyMatrixComplexDef_23 → mvpolyMatrixLinIndepDef_4

def auxDef_683 : Prop := mvpolyMatrixLinIndepDef_4 → mvpolyComplexAevalDef_12

theorem aux_lem_24677 (hF : mvpolyMatrixLinearMapDef_2) (hC : finsetCardDef_12)
    (hV : mvpolyMatrixComplexDef_27) (hN : auxDef_7700) (hB : auxDef_12099)
    (h : auxDef_683) : mvpolyComplexAevalDef_12 :=
  h (hB hF hC (hN hV))

theorem aux_lem_16975 (hF : mvpolyMatrixLinearMapDef_2) (hC : finsetCardDef_12)
    (hV : mvpolyMatrixComplexDef_27) (h : auxDef_2233) : mvpolyMatrixLinIndepDef_3 :=
  h hF hC hV

def matrixComplexProdDef_2 {g M : ℕ} (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ζ : aux_sym_10374 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aux_sym_10374 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * matrixComplexDef_138 M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * auxDef_8630 M τ (fun s => σ (f s)))

def matrixComplexExpDef_24 (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (auxDef_8359 g → ℤ) → ℂ, (∀ T, a T ≠ 0 → AuxNs2031 T ∧ t ≤ sumDef_26 T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      HasSum (fun T : auxDef_8359 g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : auxDef_8359 g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def matrixDetComplexDef_42 {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def mvpolyMatrixDetDef_24 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ' : aux_sym_10374 g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
          ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (auxDef_1708 g M) k →
              aeval (matrixComplexProdDef_2 σ ζ (matrixComplexDef_22 γ τ)) G =
                h ^ k * aeval (matrixComplexProdDef_2 σ' ζ' τ) G

def mvpolyComplexContinuousDef_3 : Prop :=
  ∀ (g M : ℕ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ)
    (G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (matrixComplexProdDef_2 σ ζ τ) G) {τ | AuxNs1421 τ}

def matrixDetComplexDef_19 : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, matrixComplexSumDef_13 c (matrixComplexDef_22 γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | AuxNs1421 τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ‖F i (matrixComplexDef_22 γ τ)‖ * ((matrixComplexDef_22 γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
      matrixComplexSumDef_13 c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ₀ ∧ matrixComplexSumDef_13 c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def matrixComplexDef_33 : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → matrixComplexExpDef_24 g L (ρ₀ * k) F → AuxNs1421 τ₀ →
    matrixComplexSumDef_13 c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixDetComplexDef_42 k F τ ≤ matrixDetComplexDef_42 k F τ₀) →
    F τ₀ = 0

def mvpolyMatrixComplexDef_31 (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (aux_sym_10374 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      matrixComplexExpDef_24 g L (ρ * k) (fun τ => eval (fun c => ζ c * matrixComplexDef_138 M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → eval (matrixComplexDef_138 M τ) G = 0

def mvpolyMatrixComplexDef_15 : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, mvpolyMatrixComplexDef_31 g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (aux_sym_10374 (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (auxDef_1708 (g + 1) M) k →
      (∀ (σ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M)
        (ζ : aux_sym_10374 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        matrixComplexExpDef_24 (g + 1) L (ρ * k) (fun τ => aeval (matrixComplexProdDef_2 σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : aux_sym_10374 (g + 1) M ≃ aux_sym_10374 (g + 1) M)
        (ζ : aux_sym_10374 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
          R ≤ ∑ j, (τ j j).im → matrixDetComplexDef_42 k (fun τ => aeval (matrixComplexProdDef_2 σ ζ τ) G) τ ≤ ε

def auxDef_4136 : Prop :=
  mvpolyMatrixDetDef_24 → mvpolyComplexContinuousDef_3 → matrixDetComplexDef_61 → matrixDetComplexDef_76 → matrixComplexDef_142 →
    matrixDetComplexDef_19 → matrixComplexDef_33 → mvpolyMatrixComplexDef_15 → mvpolyMatrixComplexDef_27

def auxDef_12755 : Prop := matrixDetComplexDef_53 → mvpolyMatrixDetDef_24

def auxDef_5800 : Prop := continuousDef_22 → mvpolyMatrixComplexDef_56 → mvpolyComplexContinuousDef_3

def auxDef_10183 : Prop :=
  mvpolyMatrixComplexDef_25 → matrixComplexDef_187 → mvpolyMatrixComplexDef_8 → mvpolyMatrixComplexDef_15

theorem aux_lem_20948 (aux_sym_5952 : matrixDetComplexDef_53) (hG : continuousDef_22)
    (hP : mvpolyMatrixComplexDef_56) (hA : matrixDetComplexDef_61) (hI : matrixDetComplexDef_76)
    (hR : matrixComplexDef_142)
    (hM : matrixDetComplexDef_19) (hL : matrixComplexDef_33) (hS : mvpolyMatrixComplexDef_25)
    (hD : matrixComplexDef_187) (h_step_6291 : mvpolyMatrixComplexDef_8) (h_step_9608 : auxDef_12755)
    (h_step_45494 : auxDef_5800) (hC : auxDef_10183) (h : auxDef_4136) :
    mvpolyMatrixComplexDef_27 :=
  h (h_step_9608 aux_sym_5952) (h_step_45494 hG hP) hA hI hR hM hL (hC hS hD h_step_6291)

end aux_sym_5167.aux_sym_6953
