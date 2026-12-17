import Proofs.NumberField.NumberFieldMatrixLog3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def aux_sym_219 (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (aux_sym_9362 A.F t)) +
    A.B.aux_sym_358 t S

def AuxNs5940 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.aux_sym_2528 ℓ (⊤ : A.M.Sub ι) = (A.aux_sym_68 ℓ).T.o.pow ι ∧ A.B.aux_sym_2528 ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.aux_sym_2528 ℓ (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) = A.B.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ ∧
    (A.B.aux_sym_2528 ℓ S).map t ≤ A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t))

def AuxNs6275 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.matrixEnnrealNnrealDef_2 ℓ (s * t) S + A.B.matrixEnnrealNnrealDef_2 ℓ t (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.matrixEnnrealNnrealDef_2 ℓ s (S.map (aux_sym_9362 A.F t)) + A.B.matrixEnnrealNnrealDef_2 ℓ t S

def AuxNs1585 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.matrixEnnrealNnrealDef_2 ℓ (q • t) S =
      A.B.matrixEnnrealNnrealDef_2 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * aux_sym_3844.aux_sym_6360 (S.map (aux_sym_9362 A.F t)))

def matrixDef_303 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.matrixEnnrealNnrealDef_2 ℓ t S = 0

def AuxNs4526 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F t') (⊥ : A.M.Sub κ) → A.B.matrixEnnrealNnrealDef_2 ℓ t S = A.B.matrixEnnrealNnrealDef_2 ℓ t' S

def AuxNs5133 : Prop :=
  ∀ (A : AuxStruct6) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def AuxNs6510 : Prop :=
  ∀ (A : AuxStruct6) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toAuxStruct53.AuxNs457 S →
    aux_sym_219 A S (s * t) + aux_sym_219 A (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      aux_sym_219 A S t + aux_sym_219 A (S.map (aux_sym_9362 A.F t)) s

def AuxNs4288 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toAuxStruct53.AuxNs457 S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    aux_sym_219 A S g ≤ aux_sym_3844.aux_sym_6360 S * Real.log q + matrixLogFinsetDef g

def AuxNs6070 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toAuxStruct53.AuxNs457 X →
    aux_sym_219 A X (aux_sym_2340 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def logDef_71 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toAuxStruct53.AuxNs457 K → q ≠ 0 →
    aux_sym_219 A K (q • aux_sym_8832 κ ι) = aux_sym_3844.aux_sym_6360 K * Real.log |(q : ℝ)|

def matrixDef_99 : Prop :=
  ∀ (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t - aux_sym_9362 A.F t') (⊥ : A.M.Sub κ) → aux_sym_219 A S t = aux_sym_219 A S t'

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
