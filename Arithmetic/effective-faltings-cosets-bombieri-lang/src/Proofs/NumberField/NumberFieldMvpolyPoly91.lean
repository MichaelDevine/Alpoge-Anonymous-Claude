module
public import Proofs.NumberField.NumberFieldMvpolyPoly86
public import Proofs.Finset.FinsetCardIUnion2
public import Proofs.MvPolynomial.MvpolyPolyMatrix121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs5658

section Field

variable {F : Type} [Field F] {d : ℕ}

def numberFieldDef_44 [NumberField F] (g : ℕ) (f : AuxNs5658 F d) : Prop :=
  d ≤ g ∧ ∀ e, AuxNs4359 g (f.form e)

def polyDef_34 (f : AuxNs5658 F d) (β : F) (i : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ P.Separable ∧ P ∣ aux_sym_8476 (f.mvpolyDef_230 β i) ∧
    ∀ s < i, IsCoprime P (aux_sym_8476 (f.mvpolyDef_230 β s))

end Field

def AuxNs6455 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : AuxNs5658 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → numberFieldDef_44 g f → ht β ≤ g →
    α ≠ 0 → ¬ f.auxDef_11535 α → f.algHomDef_166 β →
      ∀ n ≥ n₀, ∃ v, f.auxDef_1239 α β n v

def AuxNs3777 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : AuxNs5658 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → numberFieldDef_44 g f → ht β ≤ g →
    α ≠ 0 → ¬ f.auxDef_11535 α → f.auxDef_6139 β →
      ∀ n ≥ n₀, ∃ v, f.auxDef_1239 α β n v ∧ auxDef_9160 v β (f.aux_decl_327 α n)

def AuxNs4182 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → AuxNs6455 F g (B g)

def AuxNs5677 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → AuxNs3777 F g (B g)

def AuxNs701 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], AuxNs3331 g F →
    AuxNs6455 F g (B g) ∧ AuxNs3777 F g (B g)

def AuxNs5248 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : Polynomial ℤ) (α : ℤ), AuxNs4962 g f → 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∀ n ≥ B g, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def auxDef_8733 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := aux_sym_1745 (aux_sym_1727 (aux_sym_1727 (auxDef_780 A))) 9

def numberFieldMvpolyDef_8 : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F),
    P.IsHomogeneous n → AuxNs4359 g P → AuxNs3725 g (aux_sym_8476 P)

def auxDef_3387 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d), 1 ≤ d →
    numberFieldDef_44 g f → ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F,
      (∀ a, (q a).IsHomogeneous (d - 1) ∧ AuxNs4359 (G g) (q a)) ∧
        ∀ k, ∑ j, q (k, j) * f.form j = X k ^ (d - 1 + d)

def auxDef_2444 : Prop :=
  ∀ G G', Lift G G' → numberFieldMvpolyDef_8 → numberFieldPolyDef_17 G → auxDef_3387 G'

def numberFieldDef_236 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d), 1 ≤ d →
    numberFieldDef_44 g f → ∀ x : Fin 2 → F, d * finrankDef_38 x ≤ finrankDef_38 (f.apply x) + G g

def auxDef_2970 : Prop :=
  ∀ G G', Lift G G' → numberFieldMvpolyFinrankDef_120 → auxDef_3387 G → numberFieldDef_236 G'

def numberFieldFinrankFinsetDef_31 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (α : Fin 2 → F),
    finrank ℚ F ≤ g → 2 ≤ d → numberFieldDef_44 g f → α ≠ 0 → ¬ f.auxDef_11535 α → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, finrankDef_38 (f.aux_decl_327 α m) ≤ finrankDef_38 (f.aux_decl_327 α N) + N * G g ∧
        (G g ≤ N → (2 : ℝ) ^ (N - G g) ≤ finrankDef_38 (f.aux_decl_327 α N))

def auxDef_5293 : Prop := ∀ G G', Lift G G' → numberFieldDef_236 G → auxDef_9984 G → numberFieldFinrankFinsetDef_31 G'

def numberFieldFinsetSumDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : ℕ → Fin 2 → F) (β : F) (N : ℕ),
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      aux_decl_841 T ≤ ∑ m ∈ Finset.range N, finrankDef_38 (x m) + N * (ht β + 1) ∧
        ∀ v ∉ T, ∀ m < N, x m 0 ≠ β * x m 1 → ¬ AuxNs3584 v β (x m)

def finsetCardDef_86 : Prop :=
  ∀ (P : Type) (Φ : P → P) (β : P), Function.Surjective Φ →
    (∀ y₁ y₂ y₃, FinsetCardNs4.auxDef_2647 Φ y₁ → FinsetCardNs4.auxDef_2647 Φ y₂ →
      FinsetCardNs4.auxDef_2647 Φ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → False) →
    (∃ γ, Φ^[2] γ = β ∧ γ ≠ β) → ∀ D : ℕ, ∃ i ≤ D + 4, ∃ S : Finset P,
      (∀ p ∈ S, FinsetCardNs4.AuxNs4054 Φ β i p) ∧ D ≤ S.card

def numberFieldPolyDef_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F), 2 ≤ d →
    f.algHomDef_166 β → ∃ i ≤ 10, ∃ P : Polynomial F, 5 ≤ P.natDegree ∧ polyDef_34 f β i P

def auxDef_13359 : Prop := finsetCardDef_86 → numberFieldPolyDef_22

def numberFieldAevalDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F), 2 ≤ d →
    f.auxDef_6139 β → ∀ i : ℕ, ∃ x : Fin 2 → AlgebraicClosure F, x ≠ 0 ∧
      f.mvpolyAevalDef_74 β i x ∧ ∀ s < i, aeval x (f.mvpolyDef_230 β s) ≠ 0

def numberFieldFinsetCardDef_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F), 2 ≤ d →
    f.auxDef_6139 β → ∃ i ≤ 8 * d + 12, ∃ s : Finset (AlgebraicClosure F),
      8 ≤ s.card ∧ ∀ a ∈ s, f.mvpolyAevalDef_30 β i a

def auxDef_13152 : Prop := numberFieldAevalDef → numberFieldFinsetCardDef_7

def numberFieldPolyFinsetDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F) (i : ℕ)
    (s : Finset (AlgebraicClosure F)), s.Nonempty → (∀ a ∈ s, f.mvpolyAevalDef_30 β i a) →
      ∃ P Q : Polynomial F, s.card ≤ P.natDegree ∧ polyDef_34 f β i P ∧
        aux_sym_8476 (f.mvpolyDef_230 β i) = P * Q ∧ IsCoprime P Q

def auxDef_742 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : AuxNs5658 F d) (β : F) (i : ℕ), 1 ≤ d →
    aux_sym_8476 (f.mvpolyDef_230 β i) ≠ 0

def numberFieldDef_58 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F) (i : ℕ),
    numberFieldDef_44 g f → ht β ≤ g → i ≤ g →
      AuxNs3725 (G g) (aux_sym_8476 (f.mvpolyDef_230 β i)) ∧ AuxNs3725 (G g) (aux_sym_8476 (f.mvpolyDef_14 i 1))

def auxDef_3572 : Prop :=
  ∀ G G', AuxNs156 1 G G' → numberFieldMvpolyDef_8 → numberFieldMvpolyDef_3 G → numberFieldDef_58 G'

def numberFieldPolyFinsetDef_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F) (i : ℕ)
    (P : Polynomial F), 1 ≤ d → numberFieldDef_44 g f → ht β ≤ g → i ≤ g → polyDef_34 f β i P →
      AuxNs3725 (G g) P ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)), aux_decl_841 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          AuxNs3584 v β (f.apply^[i] ![a, 1]) ∧ ∀ s < i, ¬ AuxNs3584 v β (f.apply^[s] ![a, 1])

def auxDef_2820 : Prop :=
  ∀ G G', Lift G G' → numberFieldFinsetCardDef_2 → auxDef_742 → numberFieldDef_58 G → AuxNs6130 G →
    numberFieldPolyDef_18 G → numberFieldPolyDef_24 G → numberFieldPolyFinsetDef_2 G'

def numberFieldPolyFinsetDef_7 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : AuxNs5658 F d) (β : F) (i : ℕ)
    (P Q : Polynomial F), 1 ≤ d → numberFieldDef_44 g f → ht β ≤ g → i ≤ g → P.Monic →
      aux_sym_8476 (f.mvpolyDef_230 β i) = P * Q → IsCoprime P Q →
      ∃ S : Finset (HeightOneSpectrum (𝓞 F)), aux_decl_841 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) →
            auxDef_9160 v β (f.apply^[i] ![a, 1])

def auxDef_7872 : Prop :=
  ∀ G G', Lift G G' → numberFieldFinsetCardDef_2 → auxDef_742 → numberFieldDef_58 G → AuxNs6130 G →
    numberFieldPolyDef_18 G → numberFieldPolyDef_24 G → numberFieldPolyFinsetDef_7 G'

def numberFieldPolyEvalDef (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : Polynomial F), g₀ ≤ g → AuxNs3725 g P → P.Separable → ∀ x : F,
    P.eval x ≠ 0 → ((P.natDegree : ℝ) - 3) * ht x ≤ aux_sym_6625 P x + G g ∧
      ((P.natDegree : ℝ) - 6) * ht x ≤ polyFinrankIdealDef P x + G g

def numberFieldDef_36 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_2 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    numberFieldPolyEvalDef_3 F G g₀ → numberFieldPolyEvalDef F G' g₀

def numberFieldFinrankDef_86 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_3 → numberFieldFinsetSumDef_5 → numberFieldPolyDef_22 → numberFieldFinrankFinsetDef_31 G →
    numberFieldPolyFinsetDef_2 G → ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      numberFieldPolyEvalDef F G g → AuxNs6455 F g (G' g)

def numberFieldFinrankDef_55 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_3 → numberFieldFinsetSumDef_5 → numberFieldFinsetCardDef_7 → numberFieldPolyFinsetDef_3 →
    numberFieldFinrankFinsetDef_31 G → numberFieldPolyFinsetDef_2 G → numberFieldPolyFinsetDef_7 G →
      ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
        numberFieldPolyEvalDef F G g → AuxNs3777 F g (G' g)

def auxDef_3584 : Prop :=
  ∀ B, numberFieldDef_94 → AuxNs4182 ℚ B → AuxNs5248 B

end AuxNs3019.AuxNs1893
