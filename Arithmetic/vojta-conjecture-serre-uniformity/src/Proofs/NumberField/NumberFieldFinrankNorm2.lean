import Proofs.NumberField.NumberFieldNnreal6

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

def auxDef_13837 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.aux_sym_2528 ℓ (U ⊓ U') = A.B.aux_sym_2528 ℓ U ⊓ A.B.aux_sym_2528 ℓ U'

def AuxNs3717 : Prop :=
  ∀ (A : AuxStruct6) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
    (∀ ℓ : Nat.Primes, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U')) (A.B.aux_sym_2528 ℓ U ⊔ A.B.aux_sym_2528 ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.auxDef_9267 ℓ U U'

def logFinsetSumDef_23 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.AuxNs457 U → A.AuxNs457 U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' ≤ A.B.logDef_89 q U U'

def AuxNs5250 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.auxDef_13309 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * AuxStruct315.rel U U'

def AuxNs2250 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' V : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    A.B.auxDef_13309 ℓ a (U ⊔ U') V ≤ A.B.auxDef_13309 ℓ a U V + A.B.auxDef_13309 ℓ a U' V + A.B.auxDef_9267 ℓ U U'

def AuxNs4507 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' V : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    A.B.auxDef_13309 ℓ a V (U ⊓ U') ≤ A.B.auxDef_13309 ℓ a V U + A.B.auxDef_13309 ℓ a V U' + A.B.auxDef_9267 ℓ U U'

def AuxNs6369 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * AuxStruct315.rel U U' ≤
      A.B.auxDef_13309 ℓ a U U' + A.B.auxDef_9267 ℓ U U'

def AuxNs1377 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    aux_sym_4393 a = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    numberFieldFinrankNormDef_9 q a = ∑ ℓ ∈ (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def AuxNs3170 : Prop := AuxNs5250 → AuxNs1377 → auxDef_8580

def AuxNs3863 : Prop := AuxNs2250 → AuxNs4507 → AuxNs6369 → AuxNs1377 → logFinsetSumDef_23 → auxDef_14207

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
