module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

def coreArithmeticDef_2634 (m : ℕ) : ℝ := m * Real.log (2 * m)
def matrixProdMatrixDef_6 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def matrixMatrixDef_140 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((matrixProdMatrixDef_6 t : ℚ) * t k i).num
def IsAbsMatrixLePred {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def ConvexMeasureNs1194 {L : Type} [CoreArithmeticExtendNs4 L] (y : FilteredRingGrading L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def primeDef (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace MatrixLinearNs110
variable (A : MatrixLinearNs110)
def suppSumDef (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.IsPolynomialRingsExistsPred102 ℓ (y.step a ⊓ z.step (c - a)))).toReal
def primePrimeDef_26 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 ℓ S) n.pt.1
def matrixPrimeDef_10 (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.matrixMatrixPrimeDef_2 ℓ t S - A.primePrimeDef_26 ℓ S n + A.primePrimeDef_26 ℓ (card_eq_lem_12 t S) n + A.primePrimeDef_26 ℓ (IsAbsExistsPred156 t S) n
structure ConvexMeasureNs (A : MatrixLinearNs110) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  convex_measure_eq_lem_7024 : ∀ ℓ, (A.pl ℓ).convex_measure_eq_lem_7024 (n ℓ) = 0
def padicValLogPrimeDef (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))
def wittSubspaceDef_534 (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.padicValLogPrimeDef ℓ u y z
structure WittSubspaceNs624 (A : MatrixLinearNs110) (k : ℕ) extends ConvexMeasureNs2026.Data2 A.M k where
  submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v)
  one : ∀ v, (submoduleZmodDef_2 v).det = 1
  fin : ∀ v, A.ConvexMeasureReductionNs2 (z v)
  H : ℕ
  bound : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ H
variable {A}
def WittSubspaceNs624.u {k} (E : WittSubspaceNs624 A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.submoduleZmodDef_2 v 0 0 * p.1 + E.submoduleZmodDef_2 v 0 1 * p.2
def WittSubspaceNs624.ArtinGaloisNs1788 {k} (E : WittSubspaceNs624 A k) (P : Nat.Primes) (E' : ConvexMeasureNs2026.Data2 (A.res P).M k) : Prop :=
  (∀ v, E'.g v = matrixMatrixDef_262 _ (E.submoduleZmodDef_2 v)) ∧ (∀ v, E'.z v = A.primeDef_126 P (E.z v)) ∧ E'.R = E.R
def ConvexMeasureNs.triv (A : MatrixLinearNs110) : ConvexMeasureNs A := ⟨∅, fun ℓ => (A.pl ℓ).nu_2 0, fun ℓ => ((A.pl ℓ).abs_eq_zero_lem_218 0 0).2.1⟩
end MatrixLinearNs110

namespace ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def convex_measure_eq_lem_7024 (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (card_eq_lem_12 t S) - d.deg (MatrixLinearNs110.IsAbsExistsPred156 t S) + A.tau_2 t S
def matrixDef_868 (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.convex_measure_eq_lem_7024 S (matrixMatrixDef_140 t) - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log (matrixProdMatrixDef_6 t)
def matrixDef_590 (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.matrixDef_868 (S₀ ⊓ S.tensorLiouvilleDef_10 t) t
def _root_.PlacedTensorLiouville.MatrixLinearNs110.matrixDef_310 (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.PlacedTensorLiouville.matrixDef_836 (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def logAbsSumDef_2 (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.matrixDef_590 (matrixDef_310 z R) (matrixDef_836 x R) (y.step i) -
    ConvexMeasureNs826.matrixLinearDef_900 (y.step i) * (z.integrable_integral_eq_of_tendsto_lem * Real.log |(x : ℝ)|))
def logSumDef_18 (ν : ConvexMeasureNs A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.primePrimeDef_26 ℓ S (ν.n ℓ)
def logSumDef_14 (ν : ConvexMeasureNs A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def logPrimeSumDef_4 (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.suppSumDef ℓ y z

variable (C : ℝ)

def IsTensorLiouvilleLePred4 : Prop := ∀ (x : ConvexMeasureNs406 CombinatoricsGraphNs16) δ θ (h : 0 < δ) (a : ℝ≥0), x.CombinatoricsGraphNs34 →
  A.ConvexMeasureReductionNs2 (((A.F x).convex_measure_prop_lem δ θ h).convex_measure_le_lem_8 a) ∧ d.D (((A.F x).convex_measure_prop_lem δ θ h).convex_measure_le_lem_8 a) ≤ C * (norm_integral_eq_of_measurable_lem (A.F x) + δ)

def IsLogLePred24 : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs1194 y δ R → ConvexMeasureNs1194 z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.logPrimeSumDef_4 y z

def IsLogPrimeDisjointLePred : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (ν : ConvexMeasureNs A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) Chain2.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R → -d.logSumDef_14 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def IsLogCoprimeSumLePred : Prop := ∀ {k} (E : WittSubspaceNs624 A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.MatrixLinearNs2764 (primeDef p) →
  d.D (E.convex_measure_eq_lem_120 (primeDef p)) ≤ ∑ v, d.D (E.z v) + E.PolynomialRingsNs1248 ^ 2 * ht p + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)

def _root_.PlacedTensorLiouville.logDef_2 (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def IsLogCoprimeAbsLePred : Prop :=
  ∀ {k} (E : WittSubspaceNs624 A k) (R : ℕ) (p : ℤ × ℤ) (ν : ConvexMeasureNs A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.MatrixLinearNs2764 (primeDef p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ^ 2 - ∑ v, d.logSumDef_14 ν (E.z v) - logDef_2 C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) - d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (primeDef p))) ∧
    (∀ v, A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) ≤
      ht p * norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 + logDef_2 C k R E.H) ∧
    ∀ v₀, E.submoduleZmodDef_2 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ^ 2 - ∑ v, d.logSumDef_14 ν (E.z v) - logDef_2 C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) +
        d.logAbsSumDef_2 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (primeDef p))

def IsLogPrimeSumExistsPred6 : Prop := ∀ {k} (E : WittSubspaceNs624 A k), ∃ IsSumPrimeExistsPred2 : Nat.Primes → ℝ, (∀ P, 0 ≤ IsSumPrimeExistsPred2 P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, IsSumPrimeExistsPred2 P * Real.log P ≤
    2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248))) ∧
  ∀ P (E' : ConvexMeasureNs2026.Data2 (A.res P).M k), E.ArtinGaloisNs1788 P E' →
    (∀ (p : ℚ × ℚ) (p' : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P), p ≠ 0 → p' ≠ 0 →
      norm_integral_eq_of_measurable_lem ((E'.h (A.res P).mass).convex_measure_eq_lem_120 p') ^ 2 = norm_integral_eq_of_measurable_lem ((E.h A.mass).convex_measure_eq_lem_120 p) ^ 2 + 2 * IsSumPrimeExistsPred2 P) ∧
    ∀ p : ℤ × ℤ, E'.MatrixLinearNs2764 (p.1, p.2) →
      dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef p))) (E'.convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 P

def logSumDef_4 {k} (E : WittSubspaceNs624 A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.PolynomialRingsNs1248 + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.PolynomialRingsNs1248 + 1) ^ 2 * (Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) + ht p))

def IsLogPrimeCoprimeExistsPred4 : Prop := ∀ {k} (E : WittSubspaceNs624 A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.ConvexMeasureReductionNs2 ((E.h A.mass).convex_measure_eq_lem_120 (primeDef p)) ∧ d.D ((E.h A.mass).convex_measure_eq_lem_120 (primeDef p)) ≤ d.logSumDef_4 C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.logSumDef_4 C E p) ∧
    ∀ P (E' : ConvexMeasureNs2026.Data2 (A.res P).M k), E.ArtinGaloisNs1788 P E' →
      dist (A.primeDef_126 P ((E.h A.mass).convex_measure_eq_lem_120 (primeDef p))) ((E'.h (A.res P).mass).convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * err P

def IsPadicValLogPrimeExistsPred : Prop := ∀ {k} (E : WittSubspaceNs624 A k), E.MatrixLinearNs2764 (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.MatrixLinearNs2764 (u, 1) → A.ConvexMeasureReductionNs2 z' → ConvexMeasureNs2026.ConvexMeasureNs836 z' R' →
    padicValInt ℓ u * ((E.h A.mass).matrixDef_630 1 z' R' - z'.integrable_integral_eq_of_tendsto_lem * ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.convex_measure_eq_lem_120 (u, 1)) ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z'))

def IsCoprimeLePred6 : Prop :=
  ∀ (a b c : ℕ) (E : ConvexMeasureNs2026.Data2 A.M 4) (R₀ R₁ : ℕ) (ν : ConvexMeasureNs A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.ConvexMeasureReductionNs2 (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.logSumDef_14 ν (E.z 3) + A.wittSubspaceDef_534 a (E.z 3) (E.z 0) + A.wittSubspaceDef_534 b (E.z 3) (E.z 1) + A.wittSubspaceDef_534 c (E.z 3) (E.z 2) +
        d.logAbsSumDef_2 (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * norm_integral_eq_of_measurable_lem (E.z 3).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (1, -1)).matrix_linear_eq_lem_3254 + 9 * R₁ ^ 2 * Real.log c +
        (d.logSumDef_14 ν (E.z 0) + d.logSumDef_14 ν (E.z 1) + d.logSumDef_14 ν (E.z 2)) - d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (1, -1)) +
        C * E.PolynomialRingsNs1248 ^ 3 * Real.log (2 * E.PolynomialRingsNs1248)

structure IsLogLePred30 : Prop where
  nonneg : 0 ≤ C
  coreArithmeticDef_2316 : d.IsTensorLiouvilleLePred4 C
  box : d.IsLogLePred24 C
  val_fld_6558 : d.IsLogPrimeDisjointLePred C
  val_fld_4722 : d.IsLogCoprimeSumLePred C
  val_fld_4950 : d.IsLogCoprimeAbsLePred C
  goodReduction : d.IsLogPrimeSumExistsPred6 C
  node : d.IsLogPrimeCoprimeExistsPred4 C
  convex_measure_eq_lem_1400 : d.IsPadicValLogPrimeExistsPred C
  val_fld_4254 : d.IsCoprimeLePred6 C

def _root_.PlacedTensorLiouville.MatrixLinearNs110.TensorLiouvilleNs118 (A : MatrixLinearNs110) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (c * lam J)

structure ConvexMeasureNs446 (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CoreArithmeticExtendNs4 𝔏]
  v : Place 𝔏
  cls : (ℕ → A.M.F) → FilteredRingGrading 𝔏
  mv : (ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) →* (v.T.toConvexMeasureNs1682.X ≃ᵢ v.T.toConvexMeasureNs1682.X)
  core_arithmetic_mem_lem_602 : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  prop_fld_38 : ∀ g n, v.convex_measure_eq_lem_7024 (mv g n) = v.convex_measure_eq_lem_7024 n
  convex_measure_eq_lem_3182 : ∀ g, mv g Chain2.o = Chain2.o
  tendsto_eq_lem_532 : ∀ c y z, A.TensorLiouvilleNs118 lam c y → A.TensorLiouvilleNs118 lam c z →
    Tendsto (fun J => tensorLiouvilleDef_126 (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (tensorLiouvilleDef_126 (cls y) (cls z)))
  tendsto_eq_lem_386 : ∀ c y, A.TensorLiouvilleNs118 lam c y → Tendsto (fun J => (y J).integrable_integral_eq_of_tendsto_lem / lam J) 𝒰 (𝓝 (cls y).integrable_integral_eq_of_tendsto_lem)
  convex_measure_eq_lem_6310 : ∀ c y z, A.TensorLiouvilleNs118 lam c y → A.TensorLiouvilleNs118 lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  tendsto_eq_lem_468 : ∀ c y z (ξ : ℝ≥0), A.TensorLiouvilleNs118 lam c y → A.TensorLiouvilleNs118 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  artin_galois_eq_lem_2948 : ∀ c y (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16), A.TensorLiouvilleNs118 lam c y →
    v.nu_2 (cls fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) = mv g (v.nu_2 (cls y))
  core_arithmetic_eq_lem_3396 : ∀ c y (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) n, A.TensorLiouvilleNs118 lam c y →
    v.b (cls fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J)) (mv g n) = v.b (cls y) n
  prop_fld_834 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ A.ConvexMeasureReductionNs2 (z J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (R' J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.logAbsSumDef_2 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.nu_2 (ξ • cls z))))
  prop_fld_1602 : ∀ c y z (κ : ℝ), A.TensorLiouvilleNs118 lam c y → A.TensorLiouvilleNs118 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.logPrimeSumDef_4 (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.convex_measure_eq_lem_7024 n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] ConvexMeasureNs446.rk

end ConvexMeasureNs62
end PlacedTensorLiouville
