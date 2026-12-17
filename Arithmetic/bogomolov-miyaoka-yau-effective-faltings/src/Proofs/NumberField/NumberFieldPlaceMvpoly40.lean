import Proofs.NumberField.NumberFieldMvpolyFinrank6
import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def numberFieldLogDef_15 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExpDef F)

def auxDef_10380 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F

def aux_sym_8792 {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : auxDef_13814 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvpolyAevalDef_6 j G)

def numberFieldFinrankLogDef_63 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ numberFieldFinrankLogDef_102 F ∧ 2 ≤ finrankExpDef F ∧
  numberFieldLogDef_15 F ≤ 2 * auxDef_10380 F ∧ 1 ≤ auxDef_10380 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def AuxNs1995 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ aux_sym_2211 x ∧ aux_sym_4393 (x * y) = aux_sym_4393 x + aux_sym_4393 y ∧
  (∀ k : ℕ, aux_sym_4393 (x ^ k) = k * aux_sym_4393 x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * aux_sym_4393 x

def AuxNs2471 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ numberFieldFinrankLogDef_23 q r F H

def AuxNs4798 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F

def numberFieldDef_192 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ aux_sym_2211 s₀ ≤ 2 * numberFieldLogDef_15 F ∧
    r * aux_sym_2211 β ≤ aux_sym_2211 y - aux_sym_4393 y + r * numberFieldLogDef_15 F ∧ aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_4393 y + 2 * r * numberFieldLogDef_15 F

def AuxNs2699 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    aux_sym_2211 n₀ ≤ (r ^ 4 + 1) * numberFieldLogDef_15 F ∧ aux_sym_2211 y' ≤ aux_sym_2211 y + (r ^ 4 + 1) * numberFieldLogDef_15 F ∧
    (∀ j, aux_sym_2211 (u j) ≤ aux_sym_4393 y + numberFieldLogDef_15 F) ∧ aux_sym_2211 (∏ j, u j ^ (ex r j - 1)) ≤ aux_sym_4393 y + r ^ 4 * numberFieldLogDef_15 F ∧
    (1 - 2 / (r : ℝ)) * aux_sym_4393 y - aux_sym_5167.F.numberFieldIdealLogDef_5 (Ideal.span {y}) / finrank ℚ F ≤
      aux_sym_4393 (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def AuxNs936 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    aux_sym_2211 ζ' ≤ aux_sym_2211 φ + numberFieldLogDef_15 F ∧ aux_sym_2211 ρ' ≤ aux_sym_2211 β + aux_sym_2211 s₀ + numberFieldLogDef_15 F

def AuxNs4715 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ aux_sym_2211 M ≤ 2 * numberFieldLogDef_15 F ∧ aux_sym_2211 t' ≤ aux_sym_2211 x + numberFieldLogDef_15 F ∧
    aux_sym_2211 s' ≤ aux_sym_2211 y + 3 * numberFieldLogDef_15 F

def numberFieldPlaceMvpolyDef_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4157.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvpolyAevalDef_6 j G) ≠ 0 ∧ eval ![x, y] (mvpolyAevalDef_6 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      aux_sym_4157.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    aux_sym_2211 x ≤ aux_sym_4157.ht ((a : F) / b) + numberFieldLogDef_15 F + Real.log (finrank ℚ F + q + 1) ∧
    aux_sym_2211 y ≤ aux_sym_4157.ht ((a : F) / b) + numberFieldLogDef_15 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F ∧
    aux_sym_2211 (eval ![x, y] (mvpolyAevalDef_6 j G)) ≤ H + Real.log (q + 1) + q * (aux_sym_4157.ht ((a : F) / b) + numberFieldLogDef_15 F) ∧
    aux_sym_5167.F.numberFieldIdealLogDef_5 (Ideal.span {eval ![x, y] (mvpolyAevalDef_6 j G)}) / finrank ℚ F ≤ numberFieldMvpolyFinrankDef_55 q G a b + numberFieldLogDef_15 F ∧
    ∀ i, aux_sym_2211 ((mvpolyAevalDef_6 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure AuxNs5907 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvpolyDef_215 r K (mvpolyAevalDef_6 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvpolyAevalDef_6 j G) ≠ 0
  aux_sym_6685 : aux_sym_8792 j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, aux_sym_2211 ((mvpolyAevalDef_6 j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : aux_sym_2211 s₀ ≤ 2 * numberFieldLogDef_15 F ∧ aux_sym_2211 n₀ ≤ (r ^ 4 + 1) * numberFieldLogDef_15 F ∧ aux_sym_2211 M ≤ 2 * numberFieldLogDef_15 F
  value : aux_sym_2211 (aux_sym_8792 j G z) ≤ H + Real.log (q + 1) + q * (h + numberFieldLogDef_15 F)
  point : aux_sym_2211 (z (.inl 0)) ≤ h + numberFieldLogDef_15 F + Real.log (finrank ℚ F + q + 1) ∧ aux_sym_2211 (z (.inl 1)) ≤ h + numberFieldLogDef_15 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4393 (z (.inl 0))
  unit : r * aux_sym_2211 (z (.inl 2)) ≤ aux_sym_2211 (aux_sym_8792 j G z) - aux_sym_4393 (aux_sym_8792 j G z) + r * numberFieldLogDef_15 F ∧
    aux_sym_2211 (z (.inl 3)) ≤ aux_sym_4393 (aux_sym_8792 j G z) + 2 * r * numberFieldLogDef_15 F
  aux_sym_5421 : K * aux_sym_4393 (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * aux_sym_4393 (aux_sym_8792 j G z) - N - numberFieldLogDef_15 F) ≤
    aux_sym_4393 (z (.inl 7))
  fld_2701 : aux_sym_2211 (z (.inl 7)) ≤ K * aux_sym_2211 (z (.inl 0)) + aux_sym_4393 (aux_sym_8792 j G z) + r ^ 4 * numberFieldLogDef_15 F
  sizes : aux_sym_2211 (z (.inl 4)) ≤ aux_sym_2211 (z (.inl 7)) + numberFieldLogDef_15 F ∧ aux_sym_2211 (z (.inl 5)) ≤ aux_sym_2211 (z (.inl 2)) + 3 * numberFieldLogDef_15 F ∧
    aux_sym_2211 (z (.inl 6)) ≤ aux_sym_2211 (aux_sym_8792 j G z) + (r ^ 4 + 1) * numberFieldLogDef_15 F ∧
    aux_sym_2211 (z (.inl 8)) ≤ aux_sym_2211 (z (.inl 1)) + 3 * numberFieldLogDef_15 F ∧ aux_sym_2211 (z (.inl 9)) ≤ aux_sym_2211 (z (.inl 0)) + numberFieldLogDef_15 F ∧
    ∀ i, aux_sym_2211 (z (.inr i)) ≤ aux_sym_4393 (aux_sym_8792 j G z) + numberFieldLogDef_15 F

def numberFieldMvpolyFinrankDef_117 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4157.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    AuxNs5907 q r K G H (aux_sym_4157.ht ((a : F) / b)) (numberFieldMvpolyFinrankDef_55 q G a b) j z s₀ n₀ M

def numberFieldMvpolyDef_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → numberFieldFinrankLogDef_23 q r F H ≤ h →
  AuxNs5907 q r K G H h N j z s₀ n₀ M →
  MvpolyCoeffEvalStruct q r K (mvpolyAevalDef_6 j G) h N (aux_sym_4393 (aux_sym_8792 j G z)) (numberFieldFinrankLogDef_23 q r F H) z s₀ n₀ M

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
