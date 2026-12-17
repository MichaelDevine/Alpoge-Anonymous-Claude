import Proofs.NumberField.NumberFieldMvpolyFinrank138

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def aux_sym_4393 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def numberFieldIdealLogDef_5 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def auxDef_4380 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y ∧ aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 ∧ aux_sym_2211 (-x) = aux_sym_2211 x ∧ 0 ≤ aux_sym_2211 x ∧
  (y ≠ 0 → aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y) ∧
  (x ≠ 0 → 0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ finrank ℚ F * aux_sym_2211 x) ∧
      (x ≠ 0 → y ≠ 0 → aux_sym_4393 (x * y) = aux_sym_4393 x + aux_sym_4393 y) ∧
  ∀ n : ℤ, aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n ∧ aux_sym_4393 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def numberFieldPlaceFinrankDef_88 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * aux_sym_4157.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    aux_sym_4393 c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def logSumProdDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - numberFieldIdealLogDef_5 I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def aux_decl_646 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  aux_sym_4157.ht (y + 1) ≤ aux_sym_4157.ht y + Real.log 2 ∧ aux_sym_4157.ht (2 * y) ≤ aux_sym_4157.ht y + Real.log 2 ∧
  aux_sym_4157.ht y⁻¹ = aux_sym_4157.ht y ∧ aux_sym_4157.ht (y ^ 2) = 2 * aux_sym_4157.ht y ∧ aux_sym_4157.ht (-y) = aux_sym_4157.ht y

end aux_sym_5167.F
