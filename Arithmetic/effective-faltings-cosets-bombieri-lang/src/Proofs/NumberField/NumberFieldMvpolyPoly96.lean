module
public import Proofs.NumberField.NumberFieldPolyFinrank3

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module MvPolynomial aux_sym_4157

def auxDef_9693 {K : Type} [Field K] (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

structure AuxNs5658 (F : Type) [Field F] (d : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous d
  aux_sym_9625 : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace AuxNs5658

variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d)

def apply (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def aevalDef_9 (x : Fin 2 → AlgebraicClosure F) : Fin 2 → AlgebraicClosure F :=
  fun e => aeval x (f.form e)

def aux_decl_327 (α : Fin 2 → F) (n : ℕ) : Fin 2 → F := f.apply^[n] α

def auxDef_11535 (α : Fin 2 → F) : Prop :=
  ∃ i j : ℕ, i < j ∧ auxDef_9693 (f.aux_decl_327 α i) (f.aux_decl_327 α j) = 0

def algHomDef_166 (β : F) : Prop :=
  ∃ γ : Fin 2 → AlgebraicClosure F, γ ≠ 0 ∧
    (f.aevalDef_9^[2] γ) 0 = algebraMap F _ β * (f.aevalDef_9^[2] γ) 1 ∧ γ 0 ≠ algebraMap F _ β * γ 1

def mvpolyDef_14 (φ : AuxNs5658 F d) : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (mvpolyDef_14 φ i) (φ.form e)

def mvpolyDef_230 (β : F) (i : ℕ) : MvPolynomial (Fin 2) F :=
  f.mvpolyDef_14 i 0 - MvPolynomial.C β * f.mvpolyDef_14 i 1

def mvpolyAevalDef_74 (β : F) (i : ℕ) (γ : Fin 2 → AlgebraicClosure F) : Prop :=
  aeval γ (f.mvpolyDef_230 β i) = 0 ∧ ∃ k, aeval γ (pderiv k (f.mvpolyDef_230 β i)) ≠ 0

def auxDef_6139 (β : F) : Prop :=
  {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
    ∃ i, f.mvpolyAevalDef_74 β i P.rep}.Infinite

variable [NumberField F]

def AuxNs3584 (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  v.valuation F (x 0 - β * x 1) < v.valuation F (x 1)

def auxDef_9160 (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  AuxNs3584 v β x ∧ ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (x 0 / x 1 - β)

def auxDef_1239 (α : Fin 2 → F) (β : F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  AuxNs3584 v β (f.aux_decl_327 α n) ∧
    ∀ m < n, (f.aux_decl_327 α m) 0 ≠ β * (f.aux_decl_327 α m) 1 → ¬ AuxNs3584 v β (f.aux_decl_327 α m)

end AuxNs5658

def numberFieldDef_82 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : AuxNs5658 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.auxDef_11535 α →
    f.algHomDef_166 β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v, f.auxDef_1239 α β n v

def numberFieldDef_139 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : AuxNs5658 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.auxDef_11535 α →
    f.auxDef_6139 β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v,
      f.auxDef_1239 α β n v ∧ AuxNs5658.auxDef_9160 v β (f.aux_decl_327 α n)

def polyPrimeEvalDef_13 : Prop :=
  ∀ (f : Polynomial ℤ) (α : ℤ), 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def numberFieldDef_26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], numberFieldPolyDef_4 F → numberFieldDef_82 F

def numberFieldDef_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], numberFieldPolyDef_4 F → numberFieldDef_139 F

def auxDef_3130 : Prop := numberFieldPolyDef_4 ℚ → polyPrimeEvalDef_13

namespace AuxNs5658

variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d)

def aux_sym_8476 (G : MvPolynomial (Fin 2) F) : Polynomial F := aeval ![Polynomial.X, 1] G

def aux_sym_172 (x : Fin 2 → F) : F := x 0 / x 1

def polyEvalDef_27 (β : F) (i : ℕ) (g : Polynomial F) : Prop :=
  g.Monic ∧ g.Separable ∧ g ∣ aux_sym_8476 (f.mvpolyDef_230 β i) ∧
    (∀ s < i, IsCoprime g (aux_sym_8476 (f.mvpolyDef_230 β s))) ∧
    ∀ k : ℕ, (f.apply^[k] ![β, 1]) 1 ≠ 0 → g.eval (aux_sym_172 (f.apply^[k] ![β, 1])) ≠ 0

variable [NumberField F]

def finrankDef_38 (x : Fin 2 → F) : ℝ := Height.logHeight x / finrank ℚ F

def auxDef_5361 (v : HeightOneSpectrum (𝓞 F)) (x y : Fin 2 → F) : Prop :=
  v.valuation F (auxDef_9693 x y) <
    max (v.valuation F (x 0)) (v.valuation F (x 1)) *
      max (v.valuation F (y 0)) (v.valuation F (y 1))

def aux_sym_6625 (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def polyFinrankIdealDef (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1 ∧
      ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (g.eval x)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def polyFinrankIdealDef_2 (α : Fin 2 → F) (β : F) (i : ℕ) (g : Polynomial F) (n : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (aux_sym_172 (f.aux_decl_327 α (n - i))) ≤ 1 ∧
      v.valuation F (g.eval (aux_sym_172 (f.aux_decl_327 α (n - i)))) < 1 ∧
      ∃ m < n, (f.aux_decl_327 α m) 0 ≠ β * (f.aux_decl_327 α m) 1 ∧ AuxNs3584 v β (f.aux_decl_327 α m)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AuxNs5658

open AuxNs5658

def evalDef_19 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : AuxNs5658 F d) (i : ℕ) (x : Fin 2 → F),
    f.apply^[i] x = fun e => eval x (f.mvpolyDef_14 i e)

def numberFieldDef_174 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : Fin 2 → F), x 1 ≠ 0 → ht (aux_sym_172 x) = finrankDef_38 x

def numberFieldDef_160 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d), ∃ C : ℝ,
    ∀ x : Fin 2 → F, x ≠ 0 → |finrankDef_38 (f.apply x) - d * finrankDef_38 x| ≤ C

def numberFieldDef_219 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    {P : Projectivization F (Fin 2 → F) | finrankDef_38 P.rep ≤ B}.Finite

def numberFieldDef_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d), 2 ≤ d → ∃ C : ℝ,
    ∀ y : Fin 2 → F, y ≠ 0 → ∀ n : ℕ, finrankDef_38 (f.apply^[n] y) ≤ (d : ℝ) ^ n * (finrankDef_38 y + C)

def numberFieldDef_34 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (α : Fin 2 → F),
    2 ≤ d → α ≠ 0 → ¬ f.auxDef_11535 α → ∃ c C : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c * (d : ℝ) ^ n ≤ finrankDef_38 (f.aux_decl_327 α n) ∧ finrankDef_38 (f.aux_decl_327 α n) ≤ C * (d : ℝ) ^ n

def auxDef_3404 : Prop := numberFieldDef_160 → numberFieldDef_23

def auxDef_2435 : Prop := numberFieldDef_160 → numberFieldDef_219 → numberFieldDef_34

def AuxNs919 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F),
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ x y : Fin 2 → F, x ≠ 0 → y ≠ 0 →
      (auxDef_5361 v x y → auxDef_5361 v (f.apply x) (f.apply y)) ∧ (AuxNs3584 v β x ↔ auxDef_5361 v x ![β, 1])

def AuxNs150 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F), 2 ≤ d →
    f.algHomDef_166 β → ∀ D : ℕ, ∃ (i : ℕ) (g : Polynomial F),
      D ≤ g.natDegree ∧ f.polyEvalDef_27 β i g

def numberFieldPolyDef_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F), 2 ≤ d →
    f.auxDef_6139 β → ∀ D : ℕ, ∃ (i : ℕ) (g h : Polynomial F),
      D ≤ g.natDegree ∧ f.polyEvalDef_27 β i g ∧ aux_sym_8476 (f.mvpolyDef_230 β i) = g * h ∧ IsCoprime g h

def numberFieldPolyEvalDef_2 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 3) * ht x ≤ aux_sym_6625 g x + C

def numberFieldPolyEvalDef_6 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 6) * ht x ≤ polyFinrankIdealDef g x + C

def numberFieldDef_102 : Prop := ∀ (F : Type) [Field F] [NumberField F], numberFieldPolyDef_4 F → numberFieldPolyEvalDef_2 F

def numberFieldDef_218 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], numberFieldPolyEvalDef_2 F → numberFieldPolyEvalDef_6 F

def numberFieldPolyDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (α : Fin 2 → F) (β : F)
    (i : ℕ) (g : Polynomial F), 2 ≤ d → α ≠ 0 → ¬ f.auxDef_11535 α → f.polyEvalDef_27 β i g →
    ∃ C : ℝ, ∀ n ≥ i, f.polyFinrankIdealDef_2 α β i g n ≤ C * (n + 1) * (d : ℝ) ^ ((n : ℝ) / 2)

def auxDef_8887 : Prop :=
  evalDef_19 → numberFieldDef_174 → numberFieldDef_34 → AuxNs919 → AuxNs150 → numberFieldPolyDef_11 → numberFieldDef_102 →
    numberFieldDef_26

def auxDef_12772 : Prop :=
  evalDef_19 → numberFieldDef_174 → numberFieldDef_34 → numberFieldPolyDef_14 → numberFieldPolyDef_11 → numberFieldDef_102 →
    numberFieldDef_218 → numberFieldDef_57

def auxDef_1171 : Prop := numberFieldDef_82 ℚ → polyPrimeEvalDef_13

end AuxNs3019
