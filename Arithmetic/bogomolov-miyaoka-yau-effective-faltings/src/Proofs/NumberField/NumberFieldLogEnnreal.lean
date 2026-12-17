import Proofs.NumberField.NumberFieldEnnrealNnreal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def AuxNs5685 : Prop :=
  ∀ (A : AuxStruct6) (y : A.M.F) (R : ℕ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.aux_sym_377 (y.step i)

def AuxNs6256 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ), e ≤ 2 * E.aux_sym_5734 + 1 → 1 ≤ E.aux_sym_5734 →
    ∑ v, -A.D (E.z v) - 300 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ A.dg.deg (E.aux_decl_973 e)

def auxDef_4492 : Prop :=
  ∀ (A : AuxStruct6) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toAuxStruct53.AuxNs457 S →
    A.dg.deg S + A.B.aux_sym_358 (AuxNs4651.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).aux_sym_254 (aux_sym_9362 A.F (AuxNs4651.ev 0 e))) +
        A.dg.deg (S.map (aux_sym_9362 A.F (AuxNs4651.ev 0 e))) + 2 * aux_sym_9945 (e + 1)

def AuxNs3333 : Prop :=
  ∀ (A : AuxStruct6) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toAuxStruct53.AuxNs457 S →
    A.dg.deg (S.map (aux_sym_9362 A.F (AuxNs4651.aux_decl_1022 e))) ≤ A.dg.deg S + 2 * aux_sym_9945 (2 * e + 1)

def AuxNs3322 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k), E.aux_sym_10349 (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.aux_decl_973 e) - A.dg.deg (E.aux_decl_973 (e + 1)) + A.aux_sym_377 ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - e)) +
        4 * aux_sym_9945 (2 * e + 2)

def AuxNs5136 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k), E.aux_sym_10349 (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, finsetSumDef_89 A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.aux_sym_347 (0, 1)) + 400 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
