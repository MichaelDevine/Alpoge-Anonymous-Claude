import Proofs.PolynomialRings.GenusCombinatoricsGraphEq

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ex (s : ℕ) : ℕ := (s + 2) ^ (s + 2)

def AbelianHeightsNs314 (ν : RingSeminorm R) (s : ℕ) (y : R⸨X⸩) : Prop :=
  (∀ n < -(s : ℤ), y.coeff n = 0) ∧ ∀ w : ℕ, ν (y.coeff ((w : ℤ) - s)) ≤ 2 ^ (s * (w + 1))

def IsMvpolyPolySuppLtPred4 (a b : ℕ) (F : MvPolynomial (Fin 2) R) : Prop := ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def IsCoeffMvpolyPolyEqZeroPred (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := IsMvpolyPolySuppLtPred4 a b F ∧
  ∀ i j : ℕ, (aeval ![y, z] F).coeff (-(i * a + j * b : ℕ) : ℤ) = 0

structure CoreArithmeticNs2430.IsCoreArithmeticPropPred16 (C : CoreArithmeticNs2430 R g) : Prop where
  base : C.f 0 = 1 ∧ (∀ j ∈ C.card_le_of_prime_lem_16, C.f j = 0) ∧ C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1
  chain : ∀ j ∈ Set.Icc (2 * g) (4 * g), CoreArithmeticEchelonNs2 (j + 1) (C.f (j + 1)) ∧ ∃ F, IsMvpolyPolySuppEqZeroPred j (j + 1) (C.f j) (C.f (j + 1)) F
  low : ∀ h < 2 * g, CoreArithmeticEchelonNs2 (2 * g + 1) (C.f (2 * g + 1) + C.f h) ∧
    ∃ F, IsMvpolyPolySuppEqZeroPred (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1) + C.f h) F
  high : ∀ j > 4 * g + 1, C.f j = C.f (2 * g) * C.f (j - 2 * g) -
    ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) • C.f l

def CoreArithmeticNs2430.IsCombinatoricsGraphLtPred14 (C : CoreArithmeticNs2430 R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

def CoreArithmeticNs2430.IsMvpolyPolyDerivExistsPred28 (C : CoreArithmeticNs2430 R g) (t : R) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (d : R) : Prop :=
  ∃ (F₁ F₂ F₃ : MvPolynomial (Fin 2) R) (y : R⸨X⸩), IsCoeffMvpolyPolyEqZeroPred (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ ∧
    IsCoeffMvpolyPolyEqZeroPred (4 * g + 2) (4 * g + 3) (C.polynomial_rings_eq_lem_74 fun h => b h) (C.polynomial_rings_eq_lem_74 fun h => b' h) F₂ ∧
    y = t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) ∧ IsCoeffMvpolyPolyEqZeroPred (4 * g ^ 2 - 1) (13 * (4 * g ^ 2 - 1) + 1) y
      (aeval ![C.polynomial_rings_eq_lem_74 fun h => b h, C.polynomial_rings_eq_lem_74 fun h => b' h] (pderiv 1 F₂) + y * C.f (12 * (4 * g ^ 2 - 1) + 1)) F₃ ∧
    d = F₃.coeff 0

def MvpolyPolySurjStruct4 : Prop := (∀ (R σ : Type) [CommRing R] (γ : σ → R), Function.Surjective (aeval γ : MvPolynomial σ ℤ → R) →
    ∃ ν : RingSeminorm R, ν 1 ≤ 1 ∧ (∀ i, ν (γ i) ≤ 2) ∧
      ∀ (a : R) (s : ℕ), ν a ≤ 2 ^ s → ∃ P, Bounded2 (s + 1) P ∧ aeval γ P = a) ∧
  ∀ (σ : Type) (N s : ℕ) (P : MvPolynomial (Option σ) ℤ), Bounded2 s P → ∃ P₀ : MvPolynomial σ ℤ, Bounded2 (s * (N + 1)) P₀ ∧
    ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 → aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P

def IsLogExpLePred10 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R), ν 1 ≤ 1 →
  (∀ (s : ℕ) (n : ℤ) (a : R), -(s : ℤ) ≤ n → ν a ≤ 2 ^ s → AbelianHeightsNs314 ν s (single n a)) ∧
  (∀ s y, AbelianHeightsNs314 ν s y → (∀ s' ≥ s, AbelianHeightsNs314 ν s' y) ∧ AbelianHeightsNs314 ν s (-y) ∧ AbelianHeightsNs314 ν (2 * s + 1) (LaurentSeries.derivative R y) ∧
    (∀ a : R, ν a ≤ 2 ^ s → AbelianHeightsNs314 ν (2 * s) (a • y)) ∧ (∀ z, AbelianHeightsNs314 ν s z → AbelianHeightsNs314 ν (2 * s + 1) (y * z)) ∧
    ∀ n ≤ (s : ℤ), ν (y.coeff n) ≤ 2 ^ ex s) ∧
  (∀ (ι : Type) (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ), A.card ≤ 2 ^ s → (∀ i ∈ A, AbelianHeightsNs314 ν s (y i)) →
    AbelianHeightsNs314 ν (2 * s) (∑ i ∈ A, y i)) ∧
  (∀ (s : ℕ) y z (F : MvPolynomial (Fin 2) R), AbelianHeightsNs314 ν s y → AbelianHeightsNs314 ν s z → F.totalDegree ≤ s → (∀ m, ν (F.coeff m) ≤ 2 ^ s) →
    AbelianHeightsNs314 ν (ex (ex s)) (aeval ![y, z] F)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (s : ℕ), Fintype.card ι ≤ s → (∀ i j, ν (M i j) ≤ 2 ^ s) →
    ν M.det ≤ 2 ^ ex s ∧ ∀ i j, ν (M.adjugate i j) ≤ 2 ^ ex s

def WittMvpolyPolyStruct18 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → CoreArithmeticEchelonNs2 a y →
  CoreArithmeticEchelonNs2 b z → (∃! F, IsCoeffMvpolyPolyEqZeroPred a b y z F) ∧ ∀ F, IsCoeffMvpolyPolyEqZeroPred a b y z F →
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (y' z' : R'⸨X⸩), CoreArithmeticEchelonNs2 a y' → CoreArithmeticEchelonNs2 b z' → (∀ w ≤ a * b,
      y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧ z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) →
        IsCoeffMvpolyPolyEqZeroPred a b y' z' (map ρ F)) ∧
    (∀ t : R, a * t = 1 → CoreArithmeticEchelonNs2 ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F))) ∧
    ∀ (ν : RingSeminorm R) (s : ℕ), ν 1 ≤ 1 → AbelianHeightsNs314 ν s y → AbelianHeightsNs314 ν s z → a * b ≤ s → ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s

def MvpolyPolyCoeffStruct50 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (t : R) (y : R⸨X⸩) (F : MvPolynomial (Fin 2) R), 0 < a →
  0 < b → a * t = 1 → CoreArithmeticEchelonNs2 a y → IsMvpolyPolySuppLtPred4 a b F → (∃! z, CoreArithmeticEchelonNs2 b z ∧ IsMvpolyPolySuppEqZeroPred a b y z F) ∧
    ∀ z (ν : RingSeminorm R) (s : ℕ), CoreArithmeticEchelonNs2 b z → IsMvpolyPolySuppEqZeroPred a b y z F → ν 1 ≤ 1 → ν t ≤ 2 ^ s → AbelianHeightsNs314 ν s y → a * b ≤ s →
      (∀ m, ν (F.coeff m) ≤ 2 ^ s) → AbelianHeightsNs314 ν (ex^[3] s) z

def CoreArithmeticNs1008 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R), 0 < g → IsCardLePred18 g S →
  small g * t = 1 → ∃ C : CoreArithmeticNs2430 R g, C.card_le_of_prime_lem_16 = S ∧ (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsCoreArithmeticPropPred16 ∧
      ∀ C' : CoreArithmeticNs2430 R' g, IsDomain R' → C'.CoreArithmeticModelNs → C'.PolynomialRingsNs74 → C'.card_le_of_prime_lem_16 = S → (∀ p ∈ matrixLinearDef_1230 g, C'.c p.1 p.2 = ρ (x p)) →
        C.map ρ = C') ∧
    ∀ ν : RingSeminorm R, ν 1 ≤ 1 → ν t ≤ 2 → (∀ p, ν (x p) ≤ 2) → ∀ j, AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) (C.f j)

def CoreArithmeticNs140 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (h : L⸨X⸩) (e : ℕ)
  (A : Matrix ι ι L⸨X⸩), (∃ i, m i ≠ 0) → (∀ i, h * m i = ∑ j, A i j * m j) →
  (∀ i j n, (A i j).coeff n ≠ 0 → (w j : ℤ) - w i - e ≤ n ∧ n ≤ 0) → h.order ≤ Fintype.card ι * e

def CoreArithmeticNs3956 : Prop := ∀ (L : Type) [Field L] (g : ℕ) (C : CoreArithmeticNs2430 L g), 0 < g → C.IsCoreArithmeticPropPred16 →
  ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.IsCombinatoricsGraphLtPred14 i j).order ≤ ex (ex (4 * g))

def PolynomialRingsNs80 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g), 0 < g → IsCardLePred18 g C.card_le_of_prime_lem_16 → C.IsCoreArithmeticPropPred16 →
  (∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.card_le_of_prime_lem_16 → i ∉ C.card_le_of_prime_lem_16 → (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) →
  (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.IsCombinatoricsGraphLtPred14 i j = 0) → C.CoreArithmeticModelNs

def IsMvpolyPolySurjExistsPred : Prop := ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → IsCardLePred18 g S →
  Set.range co = matrixLinearDef_1230 g → ∃ (R : Type) (_ : CommRing R) (t : R) (C : CoreArithmeticNs2430 R g), small g * t = 1 ∧ C.CoreArithmeticModelNs ∧ C.card_le_of_prime_lem_16 = S ∧
    Function.Surjective (aeval (fun o : Option (Fin N) => o.elim t (C.combinatorics_graph_eq_of_finrank_lem co)) : MvPolynomial _ ℤ → R) ∧
    (∀ (L : Type) [Field L] (D : CoreArithmeticNs2430 L g), (small g : L) ≠ 0 → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 → D.card_le_of_prime_lem_16 = S → ∃ ρ, C.map ρ = D) ∧
    ∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ t) ≤ 2 →
      (∀ p, ν (ρ (C.combinatorics_graph_eq_of_finrank_lem co p)) ≤ 2) → ∀ j, AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j)

def PolynomialRingsStruct398 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (a s : ℕ) (t : R) (y z : R⸨X⸩)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), 0 < a → a ≤ s → a * t = 1 → ν 1 ≤ 1 → ν t ≤ 2 ^ s → IsCoeffEqZeroPred6 1 Φ → Φ y = single (-(a : ℤ)) 1 →
    AbelianHeightsNs314 ν s y → AbelianHeightsNs314 ν s z → AbelianHeightsNs314 ν (ex^[6] s) (Φ z)

def PolynomialRingsStruct420 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (g s : ℕ) (t : R) (C C' : CoreArithmeticNs2430 R g)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), ν 1 ≤ 1 → 4 * g + 2 ≤ s → C.CoreArithmeticModelNs → C'.CoreArithmeticModelNs → C.MatrixLinearNs62 C' 1 Φ → C.mvpolyPolyMatrixDef_90 Φ C'.card_le_of_prime_lem_16 * t = 1 →
  ν t ≤ 2 ^ s → (∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν s (Φ (C.f j))) →
    (∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (ex^[9 * (g + 1)] s) (C'.f j)) ∧ ν C'.matrix_linear_eq_lem_128 ≤ 2 ^ ex^[9 * (g + 2)] s

def PolynomialRingsStruct248 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g : ℕ) (C : CoreArithmeticNs2430 L g) (t : L), 0 < g →
  (small g : L) ≠ 0 → (2 * g : ℕ) * t = 1 → C.CoreArithmeticModelNs → (IsIntegrallyClosed C.ring ↔ ∃ b b' d,
    (∀ h, b h ≤ (4 * g + 2) ^ 4) ∧ (∀ h, b' h ≤ (4 * g + 2) ^ 4) ∧ C.IsMvpolyPolyDerivExistsPred28 t b b' d ∧ d ≠ 0)

def IsPolynomialRingsEqPred900 (g : ℕ) : ℕ := ex^[ex^[9] g] g

def IsInjLtPred (P : ∀ (g : ℕ) {N : ℕ}, Finset ℕ → (Fin N → ℕ × ℤ) → Prop) : Prop :=
  ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → IsCardLePred18 g S → Function.Injective co →
    Set.range co = matrixLinearDef_1230 g → P g S co

def IsMvpolyPolyIffPred22 : Prop := IsInjLtPred fun g {N} S co => ∃ E : Fin (IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded2 (IsPolynomialRingsEqPred900 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ C : CoreArithmeticNs2430 L g, C.IsForm S ∧ C.combinatorics_graph_eq_of_finrank_lem co = x

def IsMvpolyPolyExistsPred286 : Prop := IsInjLtPred fun g {N} S co => ∃ δ : Fin (IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded2 (IsPolynomialRingsEqPred900 g) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : CoreArithmeticNs2430 R g), IsUnit (small g : R) → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 →
    D.card_le_of_prime_lem_16 = S → D.CoreArithmeticNs946 fun l => aeval (D.combinatorics_graph_eq_of_finrank_lem co) (δ l)

def IsMvpolyPolyIffPred34 : Prop := IsInjLtPred fun g {N} S₀ co => ∀ S, IsCardLePred18 g S →
  ∃ P : Fin (IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded2 (IsPolynomialRingsEqPred900 g) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : CoreArithmeticNs2430 L g), C.IsForm S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (C.map ρ).CoreArithmeticNs3540 S b D ∧ D.combinatorics_graph_eq_of_finrank_lem co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

end Arithmetic2.MilnorWood.Genus
