import Proofs.NumberField.NumberFieldFinrankIdeal6

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField IsDedekindDomain Module

def numberFieldFinrankLogDef_102 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def auxDef_26 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + numberFieldFinrankLogDef_102 F)

def numberFieldDef_47 (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    aux_sym_4157.ht x ≤ (1 + ε) * aux_sym_4157.finrankIdealLogDef_6 x + auxDef_26 B F

def auxDef_2446 (B : ℕ → ℕ) : Prop := ∀ n : ℕ, numberFieldDef_47 (1 / (n + 1)) (B n)

def auxDef_3366 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, aux_sym_4157.aux_sym_6738 d (1 / (n + 1)) (A n)

def AuxNs3829 : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, aux_sym_4157.aux_sym_6738 d ε A

def computableDef_69 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ auxDef_3366 A

def numberFieldMvpolyFinrankDef_55 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def numberFieldMvpolyAlgHomDef_2 (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + auxDef_26 B F ≤ aux_sym_4157.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * aux_sym_4157.ht ((a : F) / b) ≤ numberFieldMvpolyFinrankDef_55 q G a b

def auxDef_11302 (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → numberFieldMvpolyAlgHomDef_2 q (1 / (n + 1)) (B q n)

def auxDef_8963 : Prop := ∀ n B : ℕ, numberFieldMvpolyAlgHomDef_2 3 (1 / ((n + 1 : ℕ) + 1)) B → numberFieldDef_47 (1 / (n + 1)) B

def numberFieldLogDef_19 : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  auxDef_26 B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankLogDef_28 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ numberFieldFinrankLogDef_102 F ∧
  (∀ B B' : ℕ, B ≤ B' → auxDef_26 B F ≤ auxDef_26 B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ auxDef_26 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + numberFieldFinrankLogDef_102 F) ≤ auxDef_26 B F) ∧
  ∀ B c : ℕ, c * auxDef_26 B F ≤ auxDef_26 (c * B) F

theorem aux_lem_23633 (h : numberFieldLogDef_19) {B : ℕ → ℕ} (hB : auxDef_2446 B) :
    auxDef_3366 fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end aux_sym_5167.aux_sym_10058
