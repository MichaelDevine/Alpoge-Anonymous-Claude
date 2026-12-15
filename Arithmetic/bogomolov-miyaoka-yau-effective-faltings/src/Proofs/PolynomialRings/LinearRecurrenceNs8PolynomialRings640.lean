import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

open scoped NNReal

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

namespace PolynomialRingsNs1054

def polynomialRingsDef_640 (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else 2⁻¹ ^ n.toNat

lemma abs_eq_lem_1560 (m n : ℕ∞) : polynomialRingsDef_640 (m + n) = polynomialRingsDef_640 m * polynomialRingsDef_640 n := by
  induction m using ENat.recTopCoe with
  | top => simp [polynomialRingsDef_640]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [polynomialRingsDef_640]
    | coe n =>
      simp only [polynomialRingsDef_640, ← Nat.cast_add, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
        pow_add]

lemma abs_le_lem_1532 : Antitone polynomialRingsDef_640 := by
  intro m n h
  induction n using ENat.recTopCoe with
  | top => simp [polynomialRingsDef_640]
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [polynomialRingsDef_640, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by exact_mod_cast h)

lemma polynomial_rings_ne_lem_42 (n : ℕ∞) : polynomialRingsDef_640 n ≤ 1 := by
  simpa [polynomialRingsDef_640] using abs_le_lem_1532 (zero_le : (0 : ℕ∞) ≤ n)

lemma polynomial_rings_ne_lem_16 {n : ℕ∞} (hn : n ≠ ⊤) : 0 < polynomialRingsDef_640 n := by
  simp [polynomialRingsDef_640, hn]

lemma prime_abs_lt_lem_4 {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : polynomialRingsDef_640 n < polynomialRingsDef_640 m := by
  induction n using ENat.recTopCoe with
  | top => exact absurd rfl hn
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [polynomialRingsDef_640, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by exact_mod_cast h)

def primeDef_96 {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) : Valuation R ℝ≥0 where
  toFun a := polynomialRingsDef_640 (emultiplicity p a)
  map_zero' := by simp [polynomialRingsDef_640, emultiplicity_zero_right]
  map_one' := by simp [polynomialRingsDef_640, emultiplicity_of_one_right hp.not_isUnit]
  map_mul' a b := by simp only [emultiplicity_mul hp, abs_eq_lem_1560]
  map_add_le_max' a b := by
    refine (abs_le_lem_1532 min_le_emultiplicity_add).trans ?_
    rcases le_total (emultiplicity p a) (emultiplicity p b) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

lemma polynomial_rings_eq_of_prime_lem_58 {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) (a : R) :
    primeDef_96 hp a = polynomialRingsDef_640 (emultiplicity p a) := rfl

end PolynomialRingsNs1054

open PolynomialRingsNs1054 in
theorem polynomial_rings_eq_lem_6894 : IsArtinGaloisEqPred2218 := by
  intro R M _ _ _ _ _ _ c hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, hp, hlt⟩ : ∃ p : R, Prime p ∧ emultiplicity p a < emultiplicity p b := by
    by_contra! h
    obtain ⟨d, rfl⟩ := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le polynomial_rings_eq_lem_496).2 h
    refine hc ⟨d, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfin : ∀ s : R, s ≠ 0 → emultiplicity p s ≠ ⊤ := fun s hs =>
    (emultiplicity_lt_top.2 (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs)).ne
  have hS : nonZeroDivisors R ≤ (primeDef_96 hp).supp.primeCompl := by
    intro s hs
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, polynomial_rings_eq_of_prime_lem_58]
    exact (polynomial_rings_ne_lem_16 (hfin s (nonZeroDivisors.ne_zero hs))).ne'
  refine ⟨(primeDef_96 hp).extendToLocalization hS M, fun x => ?_, ?_⟩
  · rw [Valuation.extendToLocalization_apply_map_apply, polynomial_rings_eq_of_prime_lem_58]
    exact polynomial_rings_ne_lem_42 _
  · rw [map_div₀, Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply, polynomial_rings_eq_of_prime_lem_58, polynomial_rings_eq_of_prime_lem_58,
      one_lt_div (polynomial_rings_ne_lem_16 (hfin b polynomial_rings_eq_lem_496))]
    exact prime_abs_lt_lem_4 hlt (hfin b polynomial_rings_eq_lem_496)

end Arithmetic2.Parshin.LinearRecurrenceNs8
