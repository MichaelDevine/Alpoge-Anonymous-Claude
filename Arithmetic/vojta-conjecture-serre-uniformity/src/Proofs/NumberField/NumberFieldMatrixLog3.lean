import Proofs.NumberField.NumberFieldMatrixNnreal2
import Proofs.NumberField.NumberFieldNnrealFinset4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

def AuxNs3938 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toAuxStruct53.AuxNs457 S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (aux_sym_9362 A.F t)) +
      A.B.aux_sym_358 t S ≤ aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 A.F t)) * Real.log q + 2 * aux_sym_9945 (Fintype.card ι + Fintype.card κ)

def AuxNs6820 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toAuxStruct53.AuxNs457 Λ →
    A.dg.deg (AuxNs6798.aux_sym_38 (aux_sym_9362 A.F t) Λ) ≤
      A.dg.deg (Λ.aux_sym_254 (aux_sym_9362 A.F t)) + aux_sym_9945 (Fintype.card ι + Fintype.card κ)

def AuxNs2112 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toAuxStruct53.AuxNs457 Λ → 1 ≤ N → aux_sym_109 t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).aux_sym_6126 Λ).map (aux_sym_9362 A.F (AuxNs6798.aux_decl_172 t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs6798.aux_decl_172 t) ((⊤ : A.M.Sub ι).aux_sym_6126 Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * aux_sym_9945 (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.aux_sym_254 (aux_sym_9362 A.F t))

def AuxNs603 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k), A.dg.deg (AuxNs6798.lam E.z E.R) = ∑ v, -A.D (E.z v)

def logFinsetSumDef_4 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.aux_sym_5734 → e ≤ 2 * E.aux_sym_5734 + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.matrixEnnrealNnrealDef_2 P (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e))
      ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R))).toReal -
      90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ A.dg.deg (E.aux_decl_973 e)

def auxDef_1260 : Prop := ∀ (A : AuxStruct6) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def AuxNs3790 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (s : A.AuxStruct4), E.aux_sym_10349 ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (auxDef_12954 E s (e + 1)) ≤ A.dg.deg (auxDef_12954 E s e) +
      A.aux_sym_377 ((E.aux_decl_973 (e + 1)).map (aux_sym_8762 ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def AuxNs4483 : Prop :=
  ∀ (A : AuxStruct6) (s : A.AuxStruct4) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toAuxStruct53.AuxNs457 S →
    A.dg.deg S - e * (e * (Real.log 2 + aux_sym_2211 s) + aux_sym_9469 A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (aux_sym_137 (matrixDef_277 (matrixDef_184 s) e)))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
