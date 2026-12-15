import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

noncomputable section

open Set Filter Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162
open Order CoreArithmeticNs52

section
variable {d D : ℕ} {V : Type} [DecidableEq V]

def IsCoreArithmeticExistsPred258 (ε : Fin d → Sym2 V) : Prop := ∀ v w, ∃ n : ℕ, combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 .univ ^ n) = w

def SchemesCurvesNs66 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V) : Prop :=
  (∀ i, ε' (j i) = ε i ∧ ¬(ε i).IsDiag) ∧ ∀ p ∉ range j, (ε' p).IsDiag

end

def IsCoreArithmeticPropPred38 (P : ∀ {d D : ℕ} {V : Type} [DecidableEq V],
    (Fin (d + 2) ↪o Fin (D + 2)) → (Fin (d + 2) → Sym2 V) → (Fin (D + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d D : ℕ) (V : Type) [DecidableEq V] [Fintype V] (j : Fin (d + 2) ↪o Fin (D + 2)) (ε : Fin (d + 2) → Sym2 V) ε',
    SchemesCurvesNs66 j ε ε' → P j ε ε'

def IsAbsExistsPred12 : Prop := IsCoreArithmeticPropPred38 fun {d D _} _ j ε ε' => ∃ (π : Order.CoreArithmeticNs212 (D + 2) →* Order.CoreArithmeticNs212 (d + 2))
  (σ : Order.CoreArithmeticNs212 (d + 2) →* Order.CoreArithmeticNs212 (D + 2)), (∀ i, π (gen (j i)) = gen i ∧ σ (gen i) = gen (j i)) ∧
  (∀ p ∉ range j, π (gen p) = 1) ∧ (∀ S, π (coreArithmeticDef_36 S) = coreArithmeticDef_36 {i | j i ∈ S}) ∧ ∀ v,
    (∀ g, combinatoricsGraphDef_16 ε v (π g) = combinatoricsGraphDef_16 ε' v g ∧ derivDef_8 ε v (π g) = π (derivDef_8 ε' v g)) ∧
    ∀ g, combinatoricsGraphDef_16 ε' v (σ g) = combinatoricsGraphDef_16 ε v g ∧ derivDef_8 ε' v (σ g) = σ (derivDef_8 ε v g)

def IsCoreArithmeticMemPred12 : Prop := CoreArithmeticNs186 fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → Closed2 ε S v → ∀ g ∈ core_arithmetic_prop_lem_12 S, combinatoricsGraphDef_16 ε v g = v → derivDef_8 ε v g = 1

def IsAbsMemPred2 : Prop := IsCoreArithmeticPropPred38 fun j ε ε' => ∀ S, (∀ v, Closed2 ε {i | j i ∈ S} v) →
  (∀ p ∈ S, ∀ q ∈ S, p ∉ range j → q ∉ range j → ∀ v ∈ ε' p, ∀ g ∈ core_arithmetic_prop_lem_12 S, combinatoricsGraphDef_16 ε' v g ∈ ε' q → p = q) → ∀ v, Closed2 ε' S v

def IsCoreArithmeticNePred16 : Prop := CoreArithmeticNs186 fun ε => ∀ S v, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε p = s(v, v) → ε q = s(v, v) → ¬Closed2 ε S v

def IsMonoAbsExistsPred : Prop := IsCoreArithmeticPropPred38 fun j ε ε' => ∀ (col : _ → ℕ) v, IsCoreArithmeticExistsPred258 ε → ¬Closed2 ε .univ v → Monotone col →
  (∀ n t : ℕ, ¬MatrixLinearNs2764 ε' .univ v (coreArithmeticDef_36 .univ ^ n * coreArithmeticDef_36 {p | col p ≤ t})) →
    (∀ n t : ℕ, ¬MatrixLinearNs2764 ε .univ v (coreArithmeticDef_36 .univ ^ n * coreArithmeticDef_36 {i | col (j i) ≤ t})) ∧
      ∀ p ∉ range j, ∃ w, ¬Closed2 ε {i | col (j i) = col p} w

def IsCoreArithmeticExistsPred384 : Prop := CoreArithmeticNs186 fun ε => ∀ S v, ¬Closed2 ε S v → ∃ g ∈ core_arithmetic_prop_lem_12 S, MatrixLinearNs2764 ε S v g

def IsMonoCardExistsPred : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (l : List (MulAut (Order.CoreArithmeticNs212 (d + 2)))), 0 < m →
  (Fintype.card V).factorial ∣ m → Monotone col → IsCombinatoricsGraphEqPred20 col m φ → (∀ ψ ∈ l, ∃ col', Monotone col' ∧ IsCombinatoricsGraphEqPred20 col' m ψ) →
    ConvexMeasureFixedNs (l.prod * φ) ε → ∀ i v, Closed2 ε (core_arithmetic_prop_of_matrix_lem col i) v

def IsCoreArithmeticNePred18 : Prop := CoreArithmeticNs186 fun ε => ∀ π φ ε', ConvexMeasureNs256 π φ → (∀ v i, combinatoricsGraphDef_16 ε' v (φ (gen i)) = matrix_lt_lem (ε i) v) →
  (∀ i, (ε i).IsDiag → ∀ v ∈ ε i, derivDef_8 ε' v (φ (gen i)) ≠ 1) → CoreArithmeticNs3616 φ ε ε'

def IsCardExistsPred96 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsCoreArithmeticExistsPred258 ε → ∃ c : {t // derivDef_8 ε v t = t ∧ MatrixLinearNs2764 ε .univ v t} → {t // derivDef_8 ε v t = t ∧ MatrixLinearNs2764 ε .univ v t} → ℝ, AbsStruct70 c ∧
    (∀ s t t', t'.1 = derivDef_8 ε v ((coreArithmeticDef_36 .univ ^ Fintype.card V)⁻¹ * t.1 * coreArithmeticDef_36 .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, CoreArithmeticNs3616 φ ε ε → ∀ s t s' t', s'.1 = derivDef_8 ε v (φ s.1) → t'.1 = derivDef_8 ε v (φ t.1) → c s' t' = c s t

def IsCoreArithmeticEqPred1450 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsCoreArithmeticExistsPred258 ε → ¬Closed2 ε .univ v → Nonempty (CombinatoricsGraphStruct2 ε v)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
