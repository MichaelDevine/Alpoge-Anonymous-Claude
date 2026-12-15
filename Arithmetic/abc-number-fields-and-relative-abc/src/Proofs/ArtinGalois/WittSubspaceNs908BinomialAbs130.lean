import Proofs.PolynomialRings.WittSubspaceNs908PolynomialRingsStruct44Part2
import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def absDef_130 (n k : ℕ) (τ : ι → ℝ) : PolynomialRingsStruct44 ι φ s → ℝ
  | Sum.inl l => ackermannBound n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def absDef_12 (n : ℕ) (hn : 0 < n) : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) := ⟨(coreArithmeticDef_1746, 0), hn⟩

def absDef_346 (n k : ℕ) (τ : ι → ℝ) : PolynomialRingsStruct44 ι φ s → ℕ
  | Sum.inl l => ackermannBound n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def IsWittSubspaceLePred124 (n k : ℕ) (τ : ι → ℝ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) => absDef_346 n k τ v.1.1 * p ^ v.1.2) a

def ConvexMeasureNs2026 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) (F.coeff a)

def wittDef (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  ConvexMeasureNs2026 p K n k hn τ (p ^ (n - 1) * E) F

def IsWittLtPred4 (n : ℕ) : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(coreArithmeticDef_1746, j), h.2⟩ else 0

def wittSumDef_2 (n IsCoreArithmeticLePred110 : ℕ) : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((IsCoreArithmeticLePred110 + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * IsWittLtPred4
      (ι := ι) (φ := φ) (s := s) p K n ^ i

def wittSubspaceDef_96 (n k : ℕ) (τ : ι → ℝ) : CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) * wittSumDef_2 p K n
      (ackermannBound n k τ l))

def MatrixLinearNs1910 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(polynomialRingsDef_772 n k : ℝ) * γ j⌉₊ + n * k

def mvpolyPolyMvpolyDef_430 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
    ι => n :=
  fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def mvpolyPolyDef_494 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArtinGaloisNs1088 p (PolynomialRingsStruct392 κ φ s) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  fun i => aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyAbsDef_80 n k τ ρ u i)
def mvpolyPolyDef_304 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n :=
  fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (IsMvpolyPolyLtPred4 s j f))) ^ g j f
end

end Arithmetic2.E.WittSubspaceNs908

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def IsSubmoduleAbsLePred12 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  restrictSupport K {a | IsWittSubspaceLePred124 p n k τ a ≤ N}
def IsSubmoduleAbsLtPred (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :=
  restrictSupport K {a | IsWittSubspaceLePred124 p n k τ a = N}
open Classical in
def polynomial_rings_eq_of_mvpoly_poly_lem_1040 (n : ℕ) (hn : 0 < n) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
  aeval fun v => if v = absDef_12 n hn then 1 else X v
def absDef_76 : PolynomialRingsStruct44 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def absDef_500 (n : ℕ) (hn : 0 < n) : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) := X (absDef_12 n hn) ^ p ^ (n - 1)
def absDef_464 (n : ℕ) : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + IsWittLtPred4 p K n
  | l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K l
end

def wittSubspaceDef_510 (n k : ℕ) : ℕ := 3 * polynomialRingsDef_772 n k * k ^ 3

def WittSubspaceHomNs : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)),
  (F ∈ IsSubmoduleAbsLePred12 p K n k τ N → G ∈ IsSubmoduleAbsLePred12 p K n k τ N' → ConvexMeasureNs2026 p K n k hn τ (N + N') (F * G) =
      ConvexMeasureNs2026 p K n k hn τ N F * ConvexMeasureNs2026 p K n k hn τ N' G) ∧
  ConvexMeasureNs2026 (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (absDef_12 n hn) ^ N' ∧
  ConvexMeasureNs2026 p K n k hn τ N (F + G) = ConvexMeasureNs2026 p K n k hn τ N F + ConvexMeasureNs2026 p K n k hn τ N G ∧
  (∀ c : K, ConvexMeasureNs2026 p K n k hn τ N (c • F) = c • ConvexMeasureNs2026 p K n k hn τ N F) ∧
  (F ∈ IsSubmoduleAbsLePred12 p K n k τ N → ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLtPred p K n k τ N) ∧
  (∀ d : ℝ, F ∈ IsSubmoduleAbsLePred p _ K 1 d → ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ IsSubmoduleAbsLePred p _ K (absDef_76 (ι := ι) (φ := φ) (s := s)) d →
      ConvexMeasureNs2026 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K absDef_76 d) ∧
  (∀ E : ℕ, F ∈ IsSubmoduleAbsLePred p _ K (absDef_130 n k τ) E ↔ F ∈ IsSubmoduleAbsLePred12 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ IsSubmoduleAbsLtPred p K n k τ N → ConvexMeasureNs2026 p K n k hn τ N (polynomial_rings_eq_of_mvpoly_poly_lem_1040 K n hn G) = G)

def PrimeStruct134 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : CoreArithmeticNs16 K (fun _ : ι => n)),
  wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (absDef_12 n hn) = 0} ∧
  wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K absDef_76 0 ∧
  (∀ d e : ℝ, P ∈ IsSubmoduleAbsLePred p _ K 1 d → P ∈ IsSubmoduleAbsLePred p _ K (fun l => (ackermannBound n k τ l : ℝ)) e →
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K (absDef_130 n k τ) (e + (n - 1) * d) ∧
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ
      (IsPolynomialRingsExistsPred102 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    IsPolynomialRingsExistsPred102 p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → PolynomialRingsStruct44 ι φ s) U))

def PrimeStruct24 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (IsCoreArithmeticLePred110 : ℕ), ∀ j < n,
  (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p K n IsCoreArithmeticLePred110).coeff j ∈ IsSubmoduleAbsLePred12 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = coreArithmeticDef_1746 ∧ 0 < v.1.2}

def IsWittPrimeSuppEqZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def ValStruct60 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
    wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyMvpolyDef_430 p n u g j f * A) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) (wittSubspaceDef_510 n k) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k)
        (wittSubspaceDef_96 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyMvpolyDef_430 p n u g j f * A)) ∈
      (Submodule.span _ {mvpolyPolyDef_304 (s := s) p n g j f} ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k)
          (mvpolyPolyDef_494 (s := s) p n k τ ρ u)) *
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_510 n k : ℝ))

def MvpolyPolyPrimeStruct54 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι φ s => n),
    α ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ β ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ γ ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧
    1 = absDef_500 p _ n hn ^ a * α + IsPolynomialRingsExistsPred102 p _ _ (X (polynomialRingsDef_220 j f 0)) ^ G * β +
      ((mvpolyPolyDef_494 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def MvpolyPolyPrimeStruct : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : PolynomialRingsStruct392 κ φ s),
  ((mvpolyPolyDef_494 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyAbsDef_80 n k τ ρ u i)) ∧
    ((mvpolyPolyDef_494 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k)
        (mvpolyPolyDef_494 (s := s) p n k τ ρ u)

def WittSubspaceNs268 : Prop := WittSubspaceHomNs → PrimeStruct134 → MvpolyPolyPrimeStruct → ValStruct60

end Arithmetic2.E.WittSubspaceNs908

end

end

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem witt_lt_lem_2 (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact witt_lt_lem_2 x (by omega)

theorem witt_eq_lem_158 [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := witt_eq_lem_158 x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]

theorem witt_eq_zero_lem [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := witt_eq_lem_158 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, witt_lt_lem_2 y i.2]
  simp

end primeDef_188

section binomial
variable {A : Type*} [CommRing A]

theorem sum_mem_lem_1222 {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have h_step_hyp_48100 : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one h_step_hyp_48100.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have h_step_hyp_16608 : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have core_arithmetic_exists_lem_630 : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h_step_hyp_16608 k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, core_arithmetic_exists_lem_630, ih]

end binomial

end Arithmetic2.E.WittSubspaceNs908

end

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section core_arithmetic_eq_lem_6186

theorem witt_subspace_eq_of_witt_lem_42 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : ArtinGaloisNs1088 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : CoreArithmeticNs16 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : ConvexMeasureNs106 (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v =>
      (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem witt_subspace_eq_of_mvpoly_poly_lem_442 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ} (z : ArtinGaloisNs1088 p ι' K)
    (R : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (P : CoreArithmeticNs16 K dep) :
    ev K h_step_hyp_6540 z (ev K dep R P) = ev K dep (ArtinGaloisNs1088.map (ev K h_step_hyp_6540 z).toRingHom R) P := by
  change (ev K h_step_hyp_6540 z).comp (aeval fun v : ConvexMeasureNs106 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, ArtinGaloisNs1088.map, WittVector.map_coeff]
  rfl

end core_arithmetic_eq_lem_6186

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

theorem witt_eq_of_coeff_lem_8 [CharP K p] {n : ℕ} (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K) (hx : (x coreArithmeticDef_1746).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x coreArithmeticDef_1746) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j =>
      if j + 1 < n then (x coreArithmeticDef_1746).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
      (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [IsWittLtPred4, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [IsWittLtPred4, hy, WittVector.coeff_mk,
            dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [IsWittLtPred4, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, witt_eq_zero_lem]

theorem witt_exists_of_coeff_lem_4 [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K)
    (hx : (x coreArithmeticDef_1746).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) * wittSumDef_2 (ι := ι) (φ := φ) (s := s) p K n
            (ackermannBound n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
          WittVector.truncate n (x coreArithmeticDef_1746) ^ ackermannBound n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := witt_eq_of_coeff_lem_8 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((ackermannBound n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n
          (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk,
          dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [wittSumDef_2, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact sum_mem_lem_1222 hmn _

end scale

end Arithmetic2.E.WittSubspaceNs908

end

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_le_of_prime_lem_36 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end Arithmetic2.E.WittSubspaceNs908

end

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem coeff_eq_of_mvpoly_poly_lem_314 {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (CoreArithmeticNs16 K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (CoreArithmeticNs16 K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoreArithmeticNs16 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C)
            (((iterateFrobenius (CoreArithmeticNs16 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, IsPolynomialRingsExistsPred102]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem artin_galois_eq_of_prime_lem_22 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : ConvexMeasureNs106 (fun _ : σ => m + 1))
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) : deg_ne_lem p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, core_arithmetic_eq_lem_15176, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem artin_galois_eq_lem_6574 : MvpolyPolyPrimeStruct := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  have h_step_hyp_40868 := coeff_eq_of_mvpoly_poly_lem_314 p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolyAbsDef_80 (s := s) n k τ ρ u i)
  refine ⟨h_step_hyp_40868, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_le_hyp_1824 : 1 ≤ polynomialRingsDef_150 k := by
    have h_dvd_hyp_98 := Nat.one_le_pow 8 k hk
    unfold polynomialRingsDef_150
    omega
  let v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct392 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct392 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_of_prime_lem_22 (σ := PolynomialRingsStruct392 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast h_le_hyp_1824
  · simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354, Nat.add_sub_cancel]
    rfl

end Arithmetic2.E.WittSubspaceNs908

end
