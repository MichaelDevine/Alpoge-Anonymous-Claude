module
public import Proofs.NumberField.NumberFieldMvpolyPoly81

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

def numberFieldPolyCoeffDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]) (n : ℕ) (b : ℝ) (x : F), P.natDegree ≤ n →
    (∀ k, ht (P.coeff k) ≤ b) → ht (P.eval x) ≤ n * ht x + (n + 1) * (b + 1)

def numberFieldDef_94 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℚ) (g : ℕ),
    (AuxNs4904 g q → ht (q : F) ≤ g) ∧ (ht (q : F) ≤ g → AuxNs4904 (3 ^ g) q)

def numberFieldPolyCoeffDef_3 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : F[X])
    (n : ℕ) (b : ℝ) (ρ : L), P ≠ 0 → P.natDegree ≤ n → (∀ k, ht (P.coeff k) ≤ b) →
      aeval ρ P = 0 → ht ρ ≤ 2 * (n + 1) * b + 1

def numberFieldFinsetCardDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Finset F) (b : ℝ), (∀ y ∈ Y, ht y ≤ b) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), aux_decl_841 S ≤ 2 * Y.card * b ∧
      ∀ v ∉ S, ∀ y ∈ Y, y ≠ 0 → v.valuation F y = 1

def numberFieldMatrixCardDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (c : ι → F) (b : ℝ), 0 ≤ b → (∀ i j, ht (M i j) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, M.mulVec x = c) → ∃ x, M.mulVec x = c ∧
        ∀ j, ht (x j) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ Fintype.card ι * (b + 1)

def numberFieldCardCoeffDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Multiset F) (b : ℝ), 0 ≤ b → (∀ r ∈ s, ht r ≤ b) →
    ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ 2 ^ s.card * (b + 1)

def numberFieldMvpolyFinrankDef_120 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) F) (n : ℕ) (b : ℝ), 0 ≤ b → (∀ j, (p j).totalDegree ≤ n) →
      (∀ j m, ht ((p j).coeff m) ≤ b) → Real.log (max (Height.mulHeightBound p) 1) ≤
        finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b))

def numberFieldPolyDef_17 (G : ℕ → ℕ) : Prop :=
  ∀ (g k : ℕ) (F : Type) [Field F] [NumberField F] (A B D : F[X]), k ≤ g → AuxNs3725 g A →
    AuxNs3725 g B → AuxNs3725 g D →
    (∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ u * A + v * B = D) →
      ∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ AuxNs3725 (G g) u ∧
        AuxNs3725 (G g) v ∧ u * A + v * B = D

def auxDef_3818 : Prop := ∀ G G', Lift G G' → numberFieldMatrixCardDef → numberFieldPolyDef_17 G'

def numberFieldPolyDef_18 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), AuxNs3725 g A →
    AuxNs3725 g B → IsCoprime A B →
      ∃ u v : F[X], AuxNs3725 (G g) u ∧ AuxNs3725 (G g) v ∧ u * A + v * B = 1

def numberFieldPolyDef_24 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A q : F[X]), A ≠ 0 → AuxNs3725 g A →
    AuxNs3725 g (A * q) → AuxNs3725 (G g) q

def auxDef_13536 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyDef_17 G → numberFieldPolyDef_18 G' ∧ numberFieldPolyDef_24 G'

def AuxNs6130 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P Q : F[X]), P ≠ 0 → AuxNs3725 g P →
    Q.Monic → Q ∣ P → AuxNs3725 (G g) Q

def auxDef_4940 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_3 → numberFieldCardCoeffDef → AuxNs6130 G'

def numberFieldPolyFinrankDef_58 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (α : F), finrank ℚ F ≤ g → ht α ≤ g →
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ AuxNs4962 (G g) f ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α

def auxDef_5397 : Prop := ∀ G G', Lift G G' → numberFieldPolyFinrankDef_58 G'

def auxDef_518 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : F[X]), finrank ℚ F ≤ g →
    AuxNs3725 g P → P.Separable → ∃ f : ℤ[X], AuxNs4962 (G g) f ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ P ∣ f.map (Int.castRingHom F)

def AuxNs2097 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_3 → numberFieldPolyFinrankDef_58 G → auxDef_518 G'

def auxDef_9984 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    {x : F | ht x ≤ g}.encard ≤ G g

def AuxNs2620 : Prop := ∀ G G', Lift G G' → numberFieldPolyFinrankDef_58 G → auxDef_9984 G'

def numberFieldMvpolyDef_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F)
    (Q : Fin 2 → MvPolynomial (Fin 2) F), AuxNs4359 g P → (∀ i, AuxNs4359 g (Q i)) →
      AuxNs4359 (G g) (MvPolynomial.bind₁ Q P)

def auxDef_3515 : Prop := ∀ G G', Lift G G' → numberFieldMvpolyDef_3 G'

def mvpolyCoeffEvalDef_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : MvPolynomial (Fin 2) ℚ), Q ≠ 0 → Q.totalDegree ≤ g →
    (∀ m, AuxNs4904 g (Q.coeff m)) → ∀ t : Fin 2 → ℚ, MvPolynomial.eval t Q = 0 →
      aux_sym_6190 (G g) t

def auxDef_14063 : Prop := ∀ G G', Lift G G' → mvpolyCoeffEvalDef_3 G'

def numberFieldPolyEvalDef_3 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : F[X]), g₀ ≤ g → AuxNs3725 g P → P.Separable → ∀ x : F, P.eval x ≠ 0 →
    ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ polyFinrankIdealDef_3 P x + G g

def numberFieldFinrankDef_79 : Prop :=
  ∀ G G', Lift G G' → numberFieldPolyCoeffDef_2 → numberFieldPolyCoeffDef_3 → auxDef_518 G → numberFieldPolyDef_24 G →
    ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ), finrank ℚ F ≤ g₀ → numberFieldPolyDef_16 F G g₀ →
      numberFieldPolyEvalDef_3 F G' g₀

def numberFieldFinsetCardDef_6 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (R : Finset F), g₀ ≤ g → R.card ≤ g → (∀ ρ ∈ R, ht ρ ≤ g) → ∀ x ∉ R,
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ finrankIdealLogDef_9 R x + G g

def numberFieldDef_24 : Prop :=
  ∀ G G', Lift G G' → numberFieldCardCoeffDef → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    numberFieldPolyEvalDef_3 F G g₀ → numberFieldFinsetCardDef_6 F G' g₀

def computableDef_149 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ,
    (Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) → Computable (auxDef_780 A)

def computableDef_192 : Prop :=
  ∀ G : ℕ → ℕ, Computable G → (∀ k, Computable (aux_sym_1745 G k)) ∧ Computable (aux_sym_1727 G)

end AuxNs3019.AuxNs1893
