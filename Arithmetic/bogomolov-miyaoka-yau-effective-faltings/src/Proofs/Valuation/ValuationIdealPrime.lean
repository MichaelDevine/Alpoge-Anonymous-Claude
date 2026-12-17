import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

open scoped NNReal

namespace aux_sym_5167.AuxNs6225.aux_sym_170

namespace ValuationIdealNs

def nnrealDef_109 (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else 2⁻¹ ^ n.toNat

lemma aux_eq_lem_16599 (m n : ℕ∞) : nnrealDef_109 (m + n) = nnrealDef_109 m * nnrealDef_109 n := by
  induction m using ENat.recTopCoe with
  | top => simp [nnrealDef_109]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [nnrealDef_109]
    | coe n =>
      simp only [nnrealDef_109, ← Nat.cast_add, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
        pow_add]

lemma aux_lem_21391 : Antitone nnrealDef_109 := by
  intro m n h
  induction n using ENat.recTopCoe with
  | top => simp [nnrealDef_109]
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [nnrealDef_109, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by exact_mod_cast h)

lemma aux_le_lem_8786 (n : ℕ∞) : nnrealDef_109 n ≤ 1 := by
  simpa [nnrealDef_109] using aux_lem_21391 (zero_le : (0 : ℕ∞) ≤ n)

lemma aux_lt_lem_441 {n : ℕ∞} (hn : n ≠ ⊤) : 0 < nnrealDef_109 n := by
  simp [nnrealDef_109, hn]

lemma aux_lt_lem_679 {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : nnrealDef_109 n < nnrealDef_109 m := by
  induction n using ENat.recTopCoe with
  | top => exact absurd rfl hn
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [nnrealDef_109, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by exact_mod_cast h)

def valuationPrimeNnrealDef {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) : Valuation R ℝ≥0 where
  toFun a := nnrealDef_109 (emultiplicity p a)
  map_zero' := by simp [nnrealDef_109, emultiplicity_zero_right]
  map_one' := by simp [nnrealDef_109, emultiplicity_of_one_right hp.not_isUnit]
  map_mul' a b := by simp only [emultiplicity_mul hp, aux_eq_lem_16599]
  map_add_le_max' a b := by
    refine (aux_lem_21391 min_le_emultiplicity_add).trans ?_
    rcases le_total (emultiplicity p a) (emultiplicity p b) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

lemma eq_of_prime_lem_136 {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) (a : R) :
    valuationPrimeNnrealDef hp a = nnrealDef_109 (emultiplicity p a) := rfl

end ValuationIdealNs

open ValuationIdealNs in
theorem aux_lem_30970 : auxDef_14046 := by
  intro R M _ _ _ _ _ _ c hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, hp, hlt⟩ : ∃ p : R, Prime p ∧ emultiplicity p a < emultiplicity p b := by
    by_contra! h
    obtain ⟨d, rfl⟩ := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le aux_sym_989).2 h
    refine hc ⟨d, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfin : ∀ s : R, s ≠ 0 → emultiplicity p s ≠ ⊤ := fun s hs =>
    (emultiplicity_lt_top.2 (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs)).ne
  have hS : nonZeroDivisors R ≤ (valuationPrimeNnrealDef hp).supp.primeCompl := by
    intro s hs
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, eq_of_prime_lem_136]
    exact (aux_lt_lem_441 (hfin s (nonZeroDivisors.ne_zero hs))).ne'
  refine ⟨(valuationPrimeNnrealDef hp).extendToLocalization hS M, fun x => ?_, ?_⟩
  · rw [Valuation.extendToLocalization_apply_map_apply, eq_of_prime_lem_136]
    exact aux_le_lem_8786 _
  · rw [map_div₀, Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply, eq_of_prime_lem_136, eq_of_prime_lem_136,
      one_lt_div (aux_lt_lem_441 (hfin b aux_sym_989))]
    exact aux_lt_lem_679 hlt (hfin b aux_sym_989)

end aux_sym_5167.AuxNs6225.aux_sym_170
