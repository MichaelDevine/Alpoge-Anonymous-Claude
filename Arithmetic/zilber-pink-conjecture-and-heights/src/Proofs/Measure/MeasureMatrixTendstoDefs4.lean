module

public import Proofs.Measure.MeasureMatrixTendsto16

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

structure aux_sym_223 extends AuxStruct262.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toAuxStruct26.Sub ι)
  fld_1412 : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  matrix_fld_28 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  aux_sym_1331 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.aux_sym_254 t ∈ C ι
  fld_1739 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.aux_sym_6126 T ∈ C (ι ⊕ κ)
  aux_sym_9569 : ℝ → ∀ {ι : Type} [Fintype ι], toAuxStruct26.Sub ι → toAuxStruct26.Sub ι
  aux_sym_7336 : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, aux_sym_9569 t S ∈ C ι
  fld_178 : ∀ t {ι} [Fintype ι] (A : L ι), aux_sym_9569 t A.1 = (shift (-t) ι A).1
  aux_sym_2354 : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, aux_sym_9569 t S ≤ S
  aux_sym_8679 : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, aux_sym_9569 t S ⊔ aux_sym_9569 φ (o.pow ι) = aux_sym_9569 t (S ⊔ aux_sym_9569 (φ - t) (o.pow ι))
  fld_2495 : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ aux_sym_9569 φ (o.pow ι) ∈ L ι
  aux_sym_3789 : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ aux_sym_9569 φ (o.pow ι)) (T ⊔ aux_sym_9569 φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toAuxStruct26.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ aux_sym_9569 n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ aux_sym_9569 n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (aux_sym_9569 (-φ) (o.pow ι)) + rel (aux_sym_9569 φ (o.pow ι)) A) atTop (𝓝 0)

namespace aux_sym_223
variable (T : aux_sym_223) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.toAuxStruct26.Sub ι
abbrev X := T.toAuxStruct262.X
def AuxNs94 (S : T.toAuxStruct26.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.aux_sym_9569 t (T.o.pow ι) = T.aux_sym_9569 t S
def aux_sym_332 (S : T.toAuxStruct26.Sub ι) : ℝ := (T.rel S (T.aux_sym_9569 1 (T.o.pow ι))).toReal
def aux_sym_204 (S S' : T.toAuxStruct26.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def aux_sym_3054 (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.aux_sym_9569 φ (T.o.pow ι)
def aux_sym_3447 (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.aux_sym_9569 φ (T.o.pow ι))).toReal
def AuxNs4482 (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def AuxNs1647 (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def aux_sym_9910 (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.AuxNs4482 s S then h.choose else ⊥
open Classical in
def auxDef_54 (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.AuxNs1647 s S then h.choose else ⊥
def aux_decl_279 (S : T.Sub ι) : T.Sub ι := T.auxDef_54 (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.aux_sym_9569 (-t) S)
def AuxNs4 (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  AuxStruct26.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.aux_sym_9569 (padicValInt ℓ q) S
def matrixDef_262 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  AuxStruct26.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end aux_sym_223

end aux_sym_4249
