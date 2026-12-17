import Proofs.NumberField.NumberFieldMatrixLog8

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_8944 {A : AuxStruct6} {k : ℕ} (E : A.B.AuxNs3693 k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.aux_sym_9587 v 0 0 * p.1 + E.aux_sym_9587 v 0 1 * p.2

def aux_sym_219 (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (aux_sym_9362 A.F t)) +
    A.B.aux_sym_358 t S

def auxDef_3456 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.aux_sym_5734 →
    aux_sym_219 A (E.aux_decl_973 (j + 1)) (aux_sym_10033.aux_sym_8762 p (j + 1)) ≤
      j * ht p * aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j)) + 3 * aux_sym_9945
          (4 * E.aux_sym_5734 + 1)

def auxDef_446 : Prop :=
  ∀ (A : AuxStruct6) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.toAuxStruct53.AuxNs457 S →
    A.dg.deg (S.map (aux_sym_9362 A.F (aux_sym_10033.auxDef_4167 p.2 (-p.1) e))) ≤
        A.dg.deg S - aux_sym_3844.aux_sym_6360 S * ht p + 2 * aux_sym_9945 (2 * e + 1)

def AuxNs1596 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).aux_sym_181) * padicValInt ℓ (auxDef_8944 E v p) *
        aux_sym_3844.aux_sym_6360 ((E.aux_decl_973 e).map (aux_sym_9362 A.F (aux_sym_10033.aux_sym_8762 p e))) -
      A.B.aux_sym_7820 ℓ ((E.aux_decl_973 e).map (aux_sym_9362 A.F (aux_sym_10033.aux_sym_8762 p e)))
        ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ (auxDef_8944 E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.matrixEnnrealNnrealDef_2 ℓ (aux_sym_10033.aux_sym_8762 p e) (E.aux_decl_973 e)).toReal

def AuxNs6244 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.aux_decl_973 (j + 1)) - A.dg.deg (E.aux_decl_973 j) + aux_sym_3844.aux_sym_6360 (E.aux_decl_973 j) * ht p - 2 * aux_sym_9945 (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (auxDef_8944 E v p) * Real.log ℓ) *
          aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.aux_sym_7820 ℓ
            ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j))
          ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ (auxDef_8944 E v p) : ℝ≥0) • E.z v)) -
        aux_sym_219 A (E.aux_decl_973 (j + 1)) (aux_sym_10033.aux_sym_8762 p (j + 1)) ≤
      A.aux_sym_377 ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j))

def AuxNs3377 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.aux_decl_973 (2 * E.aux_sym_5734)) + ht p * (aux_sym_2804 (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.aux_sym_5734 ^ 2) +
        (E.aux_sym_5734 + (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).aux_sym_181) *
          ∑ v, (E.R v - (E.z v).aux_sym_181) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (auxDef_8944 E v p) * Real.log ℓ -
        200 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.aux_sym_68 ℓ).b (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F)))
          ((A.aux_sym_68 ℓ).aux_sym_344 ((padicValInt ℓ (auxDef_8944 E v p) : ℝ≥0) • E.z v)) -
        A.D (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F)))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
