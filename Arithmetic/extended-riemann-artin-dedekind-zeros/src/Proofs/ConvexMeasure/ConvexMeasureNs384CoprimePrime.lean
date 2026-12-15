module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1530LocalMeasurableLt18
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs384
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

theorem coprime_prop_of_prime_lem {P a k : ℕ} (hP : P.Prime) (hk : k ≤ a) (ha : a < P) (n : ℕ) :
    Nat.Coprime (a.choose k) (P ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
  intro h
  have hfac : a.choose k ∣ a.factorial :=
    Dvd.intro (k.factorial * (a - k).factorial) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk])
  have := (hP.dvd_factorial).1 (h.trans hfac)
  omega

def coreArithmeticDef_1764 (m k : ℕ) : Fin (m + 1) ≃ {a : Fin (m + k + 1) // k ≤ (a : ℕ)} where
  toFun l := ⟨⟨(l : ℕ) + k, by have := l.isLt; omega⟩, by simp⟩
  invFun a := ⟨(a.1 : ℕ) - k, by have := a.1.isLt; omega⟩
  left_inv l := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have := a.2
    simp only
    omega

theorem convex_measure_prop_of_prime_zmod_lem_64 {P : Nat.Primes} {n m k : ℕ} (hP : m + k < (P : ℕ))
    {E : towerBound → Unit × Fin (m + k + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 (zmodPrimeZmodDef_6 k m E) := by
  have h1 := ConvexMeasureNs1530.convex_measure_eq_of_zmod_lem_340 hE
  have h2 := convex_measure_eq_lem_2132 (e := fun (a : Fin (m + k + 1)) ω => E ω ((), a)) h1 fun a => k ≤ (a : ℕ)
  have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h2
  let u : Fin (m + 1) → (ZMod ((P : ℕ) ^ n))ˣ := fun l =>
    ZMod.unitOfCoprime (((l : ℕ) + k).choose k)
      (coprime_prop_of_prime_lem P.2 (by omega) (by have := l.isLt; omega) n)
  let e : ({a : Fin (m + k + 1) // k ≤ (a : ℕ)} → ZMod ((P : ℕ) ^ n)) ≃
      (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
    ((coreArithmeticDef_1764 m k).symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.piCongrRight fun l : Fin (m + 1) => Units.mulLeft (u l)).trans
        ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl _)))
  have h4 := PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_eq_lem_4042 h3 e
  convert h4 using 1
  funext o α
  obtain ⟨⟨⟩, l⟩ := α
  have hl : (l : ℕ) + k ≤ m + k := by have := l.isLt; omega
  simp [zmodPrimeZmodDef_6, IsSaturated.core_arithmetic_prop_lem_12, hl, e, u, coreArithmeticDef_1764, Equiv.uniqueProd]

theorem zmod_eq_of_prime_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (n : ℕ) (ϖ : ℝ≥0) {r m k : ℕ} (artin_galois_eq_lem_782 : m + k = r) (g : CoreArithmeticNs2422) {f : ℕ → ℕ}
    (matrix_eq_lem_224 : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : r < (P : ℕ)) :
    Eqv (fun E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => primeZmodDef_58 (w := w) n ϖ m k g f P (zmodPrimeZmodDef_6 k m E)) := by
  subst artin_galois_eq_lem_782
  intro γ E hE
  exact ConvexMeasureNs1530.convex_measure_prop_of_prime_lem_22 (w := w) n ϖ m k g matrix_eq_lem_224 P γ (zmodPrimeZmodDef_6 k m E) (convex_measure_prop_of_prime_zmod_lem_64 hP hE)

end ArtinDedekindLSeries.Full.ConvexMeasureNs384
