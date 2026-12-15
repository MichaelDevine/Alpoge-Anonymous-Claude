import Proofs.WittSubspace.WittSubspaceNs908FieldMvpolyPoly1040

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

def InfPlaceFinrankLogStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ logNorm x ∧ logNorm x ≤ logHeightFinrankDef_2 x ∧ logNorm (x * y) ≤ logNorm x + logNorm y

def WittSubspaceStruct126 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (polynomialRingsDef_772 n k : ℝ) * τ l ≤ ackermannBound n k τ l ∧ ackermannBound n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : PolynomialRingsStruct44 ι Unit s, 0 ≤ polynomialRingsDef_928 (s := s) n k τ u l ∧ polynomialRingsDef_928 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () 1) = ackermannBound n k τ (u j) * absDef_50 n k

def IsWittSubspaceNeZeroPred46 : Prop := InfPlaceFinrankLogStruct4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
  (∀ j < s, g j ≤ polynomialRingsDef_150 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ absProdDef_2 s z u M ∧ logNorm (z (u j)) ≤ polynomialRingsDef_1130 k * J / 4 ∧
    0 ≤ polynomialRingsDef_592 k γ j ∧ polynomialRingsDef_592 k γ j + 1 / (polynomialRingsDef_150 k : ℝ) ≤ g j * (logNorm (z (u j)) / (polynomialRingsDef_1130 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  absProdDef_2 s z u M ≠ 0 ∧ logNorm (absProdDef_2 s z u M) ≤ polynomialRingsDef_150 k * (polynomialRingsDef_1130 k * J)

def LogPrimeStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ polynomialRingsDef_600 k * J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, mvpolyPolyDef_1270 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      polynomialRingsDef_928 (s := s) n k τ u (Sum.inl l) * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c (Sum.inl l)) - mvpolyPolyDef_1270 (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      polynomialRingsDef_1130 k * J) ∧
  mvpolyPolyDef_1270 (s := s) n k q J τ z u coreArithmeticDef_1746 * Real.log q ≤ polynomialRingsDef_928 (s := s) n k τ u coreArithmeticDef_1746 * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c coreArithmeticDef_1746) - mvpolyPolyDef_1270 (s := s) n k q J τ z u coreArithmeticDef_1746 * Real.log q) ≤
        polynomialRingsDef_1130 k * J

def IsLogPrimeNeZeroPred : Prop := InfPlaceFinrankLogStruct4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ polynomialRingsDef_600 k * J → Q' * Real.log q ≤ polynomialRingsDef_1130 k * J →
        (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () a) * Real.log q ≤
        polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () a) * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c (polynomialRingsDef_220 j () a)) - mvpolyPolyDef_1270 (s := s) n k q J τ z u
        (polynomialRingsDef_220 j () a) * Real.log q) ≤
      polynomialRingsDef_1130 k * J

def IsInfPlaceLogPrimeNeZeroPred : Prop := InfPlaceFinrankLogStruct4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ polynomialRingsDef_600 k * J → Q' * Real.log q ≤ polynomialRingsDef_1130 k * J → Q' * Real.log (3 + finrankExpDef F) ≤
        polynomialRingsDef_1130 k * J →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          finrankExpDef F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () a) * Real.log q ≤
        polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () a) * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c (polynomialRingsDef_220 j () a)) - mvpolyPolyDef_1270 (s := s) n k q J τ z u
        (polynomialRingsDef_220 j () a) * Real.log q) ≤
      polynomialRingsDef_1130 k * J

def MvpolyPolyStruct380 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (IsAbsExistsPred382 Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ IsAbsExistsPred382 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, IsMvpolyPolySubmoduleLePred6 k IsAbsExistsPred382 J (ρ i)) →
  ∀ i : PolynomialRingsStruct392 κ Unit s, IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i)

def MvpolyPolyPrimeStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : PolynomialRingsStruct392 κ Unit s,
    aeval (fun l => (absAbsDef_16 n k q J z u c l : F) / (q : F) ^ mvpolyPolyDef_1270 n k q J τ z u l)
        (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, absAbsDef_16 n k q J z u c (mvpolyPolyDef_1218 (ι := ι) s j) = z (u j)

def MvpolyPolyStruct384 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (mvpolyPolySuppDef_24 (s := s) w E U) =
      mvpolyPolySuppDef_24 (s := s) w E (MvPolynomial.map σ U)

def MvpolyPolySuppStruct12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound n k τ) a ≤ suppMvpolyPolyDef n k τ ρ i) ∧
    suppMvpolyPolyDef n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

private theorem witt_subspace_le_lem {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (h : logHeightFinrankDef_2 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 matrix_eq_zero_lem_168
  linarith

theorem polynomial_rings_le_lem_1806 (hH : InfPlaceFinrankLogStruct4) (hW : WittSubspaceStruct126) (hP : IsWittSubspaceNeZeroPred46) : PolynomialRingsNs398 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M matrix_eq_zero_lem_168 hz hu hM h_matrix_hyp_10
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => witt_subspace_le_lem matrix_eq_zero_lem_168 (hz l).1
  exact ⟨h_le_hyp_8702, (hW ι n s k τ u hn hnk fun l => ⟨h_le_hyp_8702 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M matrix_eq_zero_lem_168 hz hu hM h_matrix_hyp_10⟩

theorem polynomial_rings_eq_lem_1054 (hS : MvpolyPolyStruct380) (hV : MvpolyPolyPrimeStruct6) : MvpolyPolyPrimeStruct20 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ IsAbsExistsPred382 Q' J z ρ u τ q c matrix_eq_zero_lem_168 hQ hτ hρ hq
  obtain ⟨h_mem_hyp_1406, matrix_linear_eq_lem_8968⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk IsAbsExistsPred382 Q' J ρ u τ matrix_eq_zero_lem_168 hQ hτ (fun i => (hρ i).1) i, h_mem_hyp_1406 i⟩, matrix_linear_eq_lem_8968⟩

theorem abs_lt_lem_132 (hM : MvpolyPolyStruct384) (hW : MvpolyPolySuppStruct12) : MvpolyPolyTotDegStruct16 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (ackermannBound n k τ) (suppMvpolyPolyDef n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeight]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open NumberField

namespace WittSubspaceNs194

theorem log_le_lem_1324 (a : ℤ) : 0 ≤ artinGaloisDef a := Real.log_nonneg (le_max_left _ _)

theorem log_abs_le_lem_66 (a b : ℤ) : artinGaloisDef (a * b) ≤ artinGaloisDef a + artinGaloisDef b := by
  unfold artinGaloisDef
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem finrank_abs_le_lem_6 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end WittSubspaceNs194

open WittSubspaceNs194 in
theorem finrank_lt_lem_84 : InfPlaceFinrankLogStruct4 := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (log_le_lem_1324 _) hd.le
  · unfold logNorm Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 artinGaloisDef
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((finrank_abs_le_lem_6 x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold logNorm
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (log_abs_le_lem_66 _ _) hd.le

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 mvpolyPolySuppDef_14)

namespace PolynomialRingsNs1510

theorem polynomial_rings_le_lem_672 (n k : ℕ) : (polynomialRingsDef_772 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [polynomialRingsDef_772]

theorem artin_galois_le_lem_42 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    ackermannBound n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound
  rw [Nat.ceil_le, polynomial_rings_le_lem_672]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_rings_le_lem_62 (k : ℕ) (hk : 1 ≤ k) : 0 < polynomialRingsDef_600 k ∧ polynomialRingsDef_600 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold polynomialRingsDef_600
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem polynomial_rings_le_lem_1116 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (polynomialRingsDef_772 n k : ℝ) ∧ 1 / (polynomialRingsDef_772 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_dvd_hyp_98 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [polynomial_rings_le_lem_672]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_dvd_hyp_98⟩

theorem polynomial_rings_le_lem_1364 (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ polynomialRingsDef_1130 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [polynomialRingsDef_1130, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem polynomial_rings_le_lem_1288 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / polynomialRingsDef_1130 k ∧ a / polynomialRingsDef_1130 k ≤ 1 / 4 := by
  have h4 := polynomial_rings_le_lem_1364 k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem polynomial_rings_le_lem_708 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ absDef_50 n k ∧ absDef_50 n k ≤ 1 / 4 := by
  have := polynomial_rings_le_lem_62 k hk
  have := polynomial_rings_le_lem_1116 n k hk
  exact polynomial_rings_le_lem_1288 k hk (by linarith) (by linarith)

theorem polynomial_rings_le_lem_1188 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have val_fld_1100 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold absDef_50 polynomialRingsDef_600 polynomialRingsDef_1130
    rw [polynomial_rings_le_lem_672]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := polynomial_rings_le_lem_1288 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [polynomialRingsDef_1130] using this.2

theorem polynomial_rings_le_lem_464 {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (ackermannBound n k τ l : ℝ) * absDef_50 n k ∧ (ackermannBound n k τ l : ℝ) * absDef_50 n k ≤
        1 / 4 := by
  have ht := polynomial_rings_le_lem_708 n k hk
  have hκ : (ackermannBound n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast artin_galois_le_lem_42 n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (ackermannBound n k τ l : ℝ) * absDef_50 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * absDef_50 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := polynomial_rings_le_lem_1188 n k hk hnk

theorem mvpoly_poly_supp_eq_lem_12 {ι : Type} (w : ι → ℕ) (i : ι) : mvpolyPolySuppDef_14 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [mvpolyPolySuppDef_14, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end PolynomialRingsNs1510

open PolynomialRingsNs1510 in
theorem polynomial_rings_le_lem_182 : WittSubspaceStruct126 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := polynomial_rings_le_lem_708 n k hk
  have he := polynomial_rings_le_lem_62 k hk
  have hr := polynomial_rings_le_lem_1116 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, artin_galois_le_lem_42 n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact polynomial_rings_le_lem_464 n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [polynomialRingsDef_928, mvpolyPolyDef_390, mvpolyPolyDef_1040, mvpoly_poly_supp_eq_lem_12] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [polynomial_rings_le_lem_1364 k hk])
      · simpa [one_div] using polynomial_rings_le_lem_464 n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using polynomial_rings_le_lem_1288 k hk (a := 1 / 4 + polynomialRingsDef_600 k) (by linarith) (by linarith)
      · simpa [one_div] using polynomial_rings_le_lem_1288 k hk (a := 1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) (by linarith)
            (by linarith)
  · simp [polynomialRingsDef_928, mvpolyPolyDef_390, polynomialRingsDef_220, mvpolyPolyDef_1040, mvpoly_poly_supp_eq_lem_12]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_150 polynomialRingsDef_1130 polynomialRingsDef_592)

namespace CombinatoricsGraphNs898

variable {F : Type} [Field F] [NumberField F]

theorem polynomial_rings_eq_zero_lem_354 (hH : InfPlaceFinrankLogStruct4) : logNorm (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by simp [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, NumberField.house]
  linarith

theorem sum_prod_le_lem_26 (hH : InfPlaceFinrankLogStruct4) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    logNorm (M * ∏ i ∈ Finset.range t, f i) ≤ logNorm M + ∑ i ∈ Finset.range t, logNorm (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end CombinatoricsGraphNs898

open CombinatoricsGraphNs898 in
theorem combinatorics_graph_lt_lem_200 : IsWittSubspaceNeZeroPred46 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M matrix_eq_zero_lem_168 hz hg hM h_matrix_hyp_10
  have core_arithmetic_exists_lem_758 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast core_arithmetic_exists_lem_758
  have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
  have h_ne_hyp_406 : (k : ℝ) ≠ 0 := ne_of_gt h_lt_hyp_660
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_lt_hyp_660
  have hL : ∀ j, 0 ≤ logNorm (z (u j)) ∧ logNorm (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have coeff_ne_zero_of_val_lem : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, polynomial_rings_eq_zero_lem_354 hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : absProdDef_2 s z u M ≠ 0 := by
    unfold absProdDef_2
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact coeff_ne_zero_of_val_lem j j.isLt
  have mvpoly_poly_supp_mem_lem_114 : ((polynomialRingsDef_1130 k : ℕ) : ℝ) = 4 * k := by simp [polynomialRingsDef_1130]
  have h_le_hyp_1824 : ((polynomialRingsDef_150 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomialRingsDef_150]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_ne_zero_hyp_298, h_le_hyp_8336, hγ'⟩ := hg j hj
    have h_lt_hyp_1896 : (0 : ℝ) < 4 * k := by linarith
    have e1 : polynomialRingsDef_592 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [polynomialRingsDef_592, mvpoly_poly_supp_mem_lem_114]
    refine ⟨?_, coeff_ne_zero_of_val_lem j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_ne_zero_hyp_298 (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold absProdDef_2
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [mvpoly_poly_supp_mem_lem_114]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) h_lt_hyp_1896.le
    · have e2 : (g j : ℝ) * (logNorm (z (u j)) / ((polynomialRingsDef_1130 k : ℕ) * J)) =
          (g j * (logNorm (z (u j)) / J)) / (4 * k) := by
        rw [mvpoly_poly_supp_mem_lem_114]; field_simp
      rw [e1, e2, h_le_hyp_1824]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have core_arithmetic_eq_lem_1694 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_step_hyp_47216 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have log_height_le_lem_26 : (γ j + 1 / k) / (4 * k) ≤ (g j * (logNorm (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have h_coeff_eq_hyp_4 : logNorm (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ matrix_eq_zero_lem_168]; linarith [(hL j).2]
      have h_le_hyp_10704 : 0 ≤ logNorm (z (u j)) / J := div_nonneg (hL j).1 matrix_eq_zero_lem_168.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_ne_zero_hyp_298
      have := mul_le_mul hgk h_coeff_eq_hyp_4 h_le_hyp_10704 (by linarith)
      nlinarith
  · have h_step_hyp_30772 : logNorm (absProdDef_2 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold absProdDef_2
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (sum_prod_le_lem_26 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, logNorm (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [h_le_hyp_1824, mvpoly_poly_supp_mem_lem_114]
    have h_le_hyp_2760 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right h_le_hyp_2760 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open MvPolynomial

theorem IsTensorLiouvilleEqPred8 : MvpolyPolyStruct384 := by
  intro ι s R R' _ _ σ w E U
  unfold mvpolyPolySuppDef_24
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end
