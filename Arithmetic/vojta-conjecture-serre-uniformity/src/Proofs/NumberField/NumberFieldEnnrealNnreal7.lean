import Proofs.NumberField.NumberFieldLogEnnreal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def AuxNs6017 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.aux_sym_10349 (0, 1) → u ≠ 0 →
    E.aux_sym_10349 ((u : A.F), 1) → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.aux_sym_7152 e).matrixDef_241 1 z R - z.aux_sym_181 * E.aux_sym_7793 e) -
        2 * R * (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 e) (E.aux_decl_973 e)).toReal ≤
      A.B.aux_sym_7820 ℓ ((E.aux_decl_973 e).map (aux_sym_9362 A.F (AuxNs4651.ev u e))) ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))

def AuxNs5213 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.aux_sym_10349 (0, 1) → u ≠ 0 →
    E.aux_sym_10349 ((u : A.F), 1) → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 z R →
    padicValInt ℓ u * ((E.h A.aux_sym_127).matrixDef_241 1 z R - z.aux_sym_181 * ∑ v, (E.z v).aux_sym_181) - 2 * R * finsetSumDef_89 A E ℓ ≤
      (A.aux_sym_68 ℓ).b (E.aux_sym_347 ((u : A.F), 1)) ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
