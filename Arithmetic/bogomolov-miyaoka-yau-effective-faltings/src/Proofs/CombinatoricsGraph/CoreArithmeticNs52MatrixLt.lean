import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Order

variable {d : ℕ} {V : Type} [DecidableEq V]

def matrix_lt_lem (e : Sym2 V) : Perm V := Sym2.lift ⟨fun p q => swap p q, swap_comm⟩ e

def sum_eq_lem_1714 (ε : Fin d → Sym2 V) : V → List (Fin d) → V × List (Fin d)
  | v, [] => (v, [])
  | v, i :: l => if v ∈ ε i then ((sum_eq_lem_1714 ε (matrix_lt_lem (ε i) v) l).1, i :: (sum_eq_lem_1714 ε (matrix_lt_lem (ε i) v) l).2) else sum_eq_lem_1714 ε v l

def sum_exists_of_lin_indep_lem (g : Order.CoreArithmeticNs212 d) : List (Fin d) := Classical.epsilon fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g

def combinatoricsGraphDef_16 (ε : Fin d → Sym2 V) (v : V) (g : Order.CoreArithmeticNs212 d) : V := (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem g)).1

def derivDef_8 (ε : Fin d → Sym2 V) (v : V) (g : Order.CoreArithmeticNs212 d) : Order.CoreArithmeticNs212 d := abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem g)).2

def core_arithmetic_prop_lem_12 (S : Finset (Fin d)) : Subgroup (Order.CoreArithmeticNs212 d) := Subgroup.closure (gen '' S)

def MatrixLinearNs2764 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (g : Order.CoreArithmeticNs212 d) : Prop :=
  ∀ n : ℤ, derivDef_8 ε v g ≠ derivDef_8 ε v (coreArithmeticDef_36 S ^ n)

def Closed2 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) : Prop := ∃ n : ℕ, 0 < n ∧ derivDef_8 ε v (coreArithmeticDef_36 S ^ n) = 1

def cardDef_74 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) : ℕ := Nat.card (Quot fun v w => combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S) = w)

def CoreArithmeticNs3616 (φ : MulAut (Order.CoreArithmeticNs212 d)) (ε ε' : Fin d → Sym2 V) : Prop := φ (coreArithmeticDef_36 .univ) = coreArithmeticDef_36 .univ ∧ ∀ v g,
  combinatoricsGraphDef_16 ε' v (φ g) = combinatoricsGraphDef_16 ε v g ∧ (derivDef_8 ε' v (φ g) = 1 ↔ derivDef_8 ε v g = 1) ∧
    ∀ h, coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε' v (φ g)) (derivDef_8 ε' v (φ h)) = coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v g) (derivDef_8 ε v h)

def ConvexMeasureFixedNs (φ : MulAut (Order.CoreArithmeticNs212 d)) (ε : Fin d → Sym2 V) : Prop := ∀ v g, derivDef_8 ε v (φ g) = derivDef_8 ε v g

def core_arithmetic_prop_of_matrix_lem (col : Fin d → ℕ) (i : Fin d) : Finset (Fin d) := {j | col j = col i}

def IsCombinatoricsGraphEqPred20 (col : Fin d → ℕ) (m : ℕ) (φ : MulAut (Order.CoreArithmeticNs212 d)) : Prop :=
  ∀ i, φ (gen i) = (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m)⁻¹ * gen i * coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m

def IsCombinatoricsGraphExistsPred4 (ε : Fin d → Sym2 V) : Prop := (∀ i, ¬(ε i).IsDiag) ∧ ∀ v w, ∃ n : ℕ, combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 .univ ^ n) = w

def CoreArithmeticNs186 (P : ∀ {d : ℕ} {V : Type} [DecidableEq V] [Fintype V], (Fin (d + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V), P ε

def IsCombinatoricsGraphMemPred : Prop := CoreArithmeticNs186 fun {_ V} _ _ ε => ∀ v,
  (∀ l, combinatoricsGraphDef_16 ε v (abs_sum_exists_of_deg_lem l) = (sum_eq_lem_1714 ε v l).1 ∧ derivDef_8 ε v (abs_sum_exists_of_deg_lem l) = abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v l).2) ∧
  combinatoricsGraphDef_16 ε v 1 = v ∧ derivDef_8 ε v 1 = 1 ∧
  (∀ i, combinatoricsGraphDef_16 ε v (gen i) = matrix_lt_lem (ε i) v ∧ derivDef_8 ε v (gen i) = if v ∈ ε i then gen i else 1) ∧ ∀ g,
    (∀ h, combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h ∧ derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h) ∧
    combinatoricsGraphDef_16 ε v (derivDef_8 ε v g) = combinatoricsGraphDef_16 ε v g ∧ derivDef_8 ε v (derivDef_8 ε v g) = derivDef_8 ε v g ∧
    (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem (derivDef_8 ε v g))).2 = sum_exists_of_lin_indep_lem (derivDef_8 ε v g) ∧ combinatoricsGraphDef_16 ε v (g ^ (Fintype.card V).factorial) = v ∧
    ∀ S, g ∈ core_arithmetic_prop_lem_12 S → derivDef_8 ε v g ∈ core_arithmetic_prop_lem_12 S ∧ ∀ i ∈ sum_exists_of_lin_indep_lem g, i ∈ S

def IsPrimeEqPred8 : Prop := CoreArithmeticNs186 fun ε => CoreArithmeticNs3616 1 ε ε ∧
  (∀ φ ε', CoreArithmeticNs3616 φ ε ε' → CoreArithmeticNs3616 φ⁻¹ ε' ε ∧ (∀ ψ ε'', CoreArithmeticNs3616 ψ ε' ε'' → CoreArithmeticNs3616 (ψ * φ) ε ε'') ∧
    ∀ v g, (∀ h, derivDef_8 ε' v (φ g) = derivDef_8 ε' v (φ h) ↔ derivDef_8 ε v g = derivDef_8 ε v h) ∧ (MatrixLinearNs2764 ε' .univ v (φ g) ↔ MatrixLinearNs2764 ε .univ v g)) ∧
  ∀ ε', (∀ i, ¬(ε i).IsDiag) → (∀ i, matrix_lt_lem (ε' i) = matrix_lt_lem (ε i)) → ε' = ε

def CoreArithmeticNs826 : Prop := CoreArithmeticNs186 fun ε => ∀ a b φ ε', IsCoreArithmeticEqPred504 a b φ → ε' b = ε a → ε' a = (ε b).map (matrix_lt_lem (ε a)) →
  ∃ u : _ → ℤ, ∀ v, ∀ g ∈ core_arithmetic_prop_lem_12 {a, b}, combinatoricsGraphDef_16 ε' v (φ g) = combinatoricsGraphDef_16 ε v g ∧ (derivDef_8 ε' v (φ g) = 1 ↔ derivDef_8 ε v g = 1) ∧
    coreArithmeticDef_330 (derivDef_8 ε' v (φ g)) = coreArithmeticDef_330 (derivDef_8 ε v g) + u (combinatoricsGraphDef_16 ε v g) - u v

def IsCombinatoricsGraphNePred4 : Prop := CoreArithmeticNs186 fun ε => ∀ a b φ ε', IsCoreArithmeticEqPred504 a b φ → ε' b = ε a → ε' a = (ε b).map (matrix_lt_lem (ε a)) →
  (∀ i, i ≠ a → i ≠ b → ε' i = ε i) → CoreArithmeticNs3616 φ ε ε'

def IsCombinatoricsGraphEqPred10 : Prop := CoreArithmeticNs186 fun ε => ∀ π φ ε', ConvexMeasureNs256 π φ → (∀ i, ¬(ε i).IsDiag) →
  (∀ v i, combinatoricsGraphDef_16 ε' v (φ (gen i)) = matrix_lt_lem (ε i) v) → CoreArithmeticNs3616 φ ε ε'

def MatrixLinearNs1578 : Prop := CoreArithmeticNs186 fun ε => ∀ S v, ∀ h ∈ core_arithmetic_prop_lem_12 S, derivDef_8 ε v h ≠ 1 → derivDef_8 ε v h ≠ derivDef_8 ε v (coreArithmeticDef_36 S) →
  coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S)) (derivDef_8 ε v h) = 1

def Chain2 : Prop := CoreArithmeticNs186 fun ε => ∀ S v,
  (¬Closed2 ε S v → (Function.Injective fun n : ℤ => derivDef_8 ε v (coreArithmeticDef_36 S ^ n)) ∧ ∀ m n : ℤ, m < n → 0 < m ∨ n < 0 →
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ m)) (derivDef_8 ε v (coreArithmeticDef_36 S ^ n)) = 1) ∧
  ∀ h ∈ core_arithmetic_prop_lem_12 S, MatrixLinearNs2764 ε S v h → ¬Closed2 ε S v ∧ ¬Closed2 ε S (combinatoricsGraphDef_16 ε v h) ∧
    (∀ n : ℕ, 0 < n → coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ n)) (derivDef_8 ε v h) = 1 ∧
      coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v h) (derivDef_8 ε v (h * coreArithmeticDef_36 S ^ n)) = 1) ∧
    (∀ g, ∀ᶠ n : ℕ in atTop, coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ n * g)) (derivDef_8 ε v h) = 1) ∧
    ∀ g ∈ core_arithmetic_prop_lem_12 S, MatrixLinearNs2764 ε S v g → ∀ (n : ℤ) w, combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 S ^ n) = v →
      coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε w (coreArithmeticDef_36 S ^ n * g)) (derivDef_8 ε w (coreArithmeticDef_36 S ^ n * h)) = coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v g) (derivDef_8 ε v h)

def ValStruct2 : Prop := CoreArithmeticNs186 fun ε => ∀ S v, ∀ h ∈ core_arithmetic_prop_lem_12 S, MatrixLinearNs2764 ε S v h → ∀ r r' : ℕ, 0 < r → combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ r) = v →
  derivDef_8 ε v (coreArithmeticDef_36 S ^ r * h) ≠ derivDef_8 ε v (h * coreArithmeticDef_36 S ^ r')

def CoreArithmeticNs360 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V)
  (S : Finset (Fin (d + 2))), (∀ i, ¬(ε i).IsDiag) → (S.card + cardDef_74 ε S = Fintype.card V ↔ ∀ v, Closed2 ε S v)

def IsCombinatoricsGraphEqPred16 : Prop := CoreArithmeticNs186 fun ε => ∀ φ col, CoreArithmeticNs3616 φ ε ε →
  (∀ i, φ (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i)) = coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ∧ ∀ v, Closed2 ε (core_arithmetic_prop_of_matrix_lem col i) v) → ConvexMeasureFixedNs φ ε

def IsCardAbsSumExistsPred : Prop := CoreArithmeticNs186 fun ε => ∀ S, (∀ v (n : ℕ), (∀ j ∈ Icc 1 (n + 1), derivDef_8 ε v (coreArithmeticDef_36 S ^ j) ≠ 1) →
    coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
      ((sum_exists_of_lin_indep_lem (derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ j)) (coreArithmeticDef_36 S))).length : ℤ) - 2 * n - 1) ∧
  ((∀ i, ¬(ε i).IsDiag) → ∀ A : Finset _, (∀ i ∈ S, ∀ v ∈ A, matrix_lt_lem (ε i) v ∈ A) →
    ∑ v ∈ A, (sum_exists_of_lin_indep_lem (derivDef_8 ε v (coreArithmeticDef_36 S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i})

def ConvexMeasureConeNs2 : Prop := CoreArithmeticNs186 fun {d _} _ _ ε => ∀ col v, IsCombinatoricsGraphExistsPred4 ε → Monotone col → ¬Closed2 ε .univ v →
  (∃ n t : ℕ, MatrixLinearNs2764 ε .univ v (coreArithmeticDef_36 .univ ^ n * coreArithmeticDef_36 {j | col j ≤ t})) ∨ ∃ i,
    (∀ j, col j ≠ col i → ∀ w, Closed2 ε (core_arithmetic_prop_of_matrix_lem col j) w) ∧ (core_arithmetic_prop_of_matrix_lem col i).card + cardDef_74 ε (core_arithmetic_prop_of_matrix_lem col i) = d + 3 ∧
      ∀ w, ∀ g ∈ core_arithmetic_prop_lem_12 (core_arithmetic_prop_of_matrix_lem col i), ∃ n : ℕ, combinatoricsGraphDef_16 ε w g = combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ n)

def IsCombinatoricsGraphExistsPred48 : Prop := CoreArithmeticNs186 fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ¬Closed2 ε S v → ∃ g ∈ core_arithmetic_prop_lem_12 S, MatrixLinearNs2764 ε S v g

def IsMonoCardIffPred : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.CoreArithmeticNs212 (d + 2))), (Fintype.card V).factorial ∣ m → Monotone col →
  IsCombinatoricsGraphEqPred20 col m φ → ∀ v g, (derivDef_8 ε v (φ g) = 1 ↔ derivDef_8 ε v g = 1) ∧
    (derivDef_8 ε v (φ g) = derivDef_8 ε v g ∨ coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v g) (derivDef_8 ε v (φ g)) = 1)

def ConvexMeasureNs : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (l : List (MulAut (Order.CoreArithmeticNs212 (d + 2)))), (∀ i, ¬(ε i).IsDiag) →
  0 < m → (Fintype.card V).factorial ∣ m → Monotone col → IsCombinatoricsGraphEqPred20 col m φ →
  (∀ ψ ∈ l, ∃ col', Monotone col' ∧ IsCombinatoricsGraphEqPred20 col' m ψ) → ConvexMeasureFixedNs (l.prod * φ) ε → ∀ i v, Closed2 ε (core_arithmetic_prop_of_matrix_lem col i) v

structure CombinatoricsGraphStruct2 [Fintype V] (ε₀ : Fin d → Sym2 V) (v : V) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : IsCoreArithmeticEventuallyPred N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  val_fld_2056 : AbsStruct70 c
  matrix_eq_lem_1508 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  κ : (Fin d → Sym2 V) → MulAut (Order.CoreArithmeticNs212 d) → (Fin d → Sym2 V) → G
  pt : (Fin d → Sym2 V) → Order.CoreArithmeticNs212 d → T
  witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ ε, (∃ β, CoreArithmeticNs3616 β ε ε₀) →
    (∀ φ ε', CoreArithmeticNs3616 φ ε ε' → (∀ ψ ε'', CoreArithmeticNs3616 ψ ε' ε'' → κ ε (ψ * φ) ε'' = κ ε' ψ ε'' * κ ε φ ε') ∧
      ∀ g, MatrixLinearNs2764 ε .univ v g → κ ε φ ε' • pt ε g = pt ε' (φ g)) ∧
    (∀ φ, CoreArithmeticNs3616 φ ε ε → (κ ε φ ε = 1 ↔ ConvexMeasureFixedNs φ ε)) ∧ ∀ g, MatrixLinearNs2764 ε .univ v g → ∀ (n : ℤ) s,
      c s (pt ε ((coreArithmeticDef_36 .univ ^ (Fintype.card V * n))⁻¹ * g * coreArithmeticDef_36 .univ ^ (Fintype.card V * n))) = c s (pt ε g) + n

attribute [instance] CombinatoricsGraphStruct2.grp CombinatoricsGraphStruct2.act

def IsCardExistsPred4 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsCombinatoricsGraphExistsPred4 ε → ∃ c : {t // derivDef_8 ε v t = t ∧ MatrixLinearNs2764 ε .univ v t} → {t // derivDef_8 ε v t = t ∧ MatrixLinearNs2764 ε .univ v t} → ℝ, AbsStruct70 c ∧
    (∀ s t t', t'.1 = derivDef_8 ε v ((coreArithmeticDef_36 .univ ^ Fintype.card V)⁻¹ * t.1 * coreArithmeticDef_36 .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, CoreArithmeticNs3616 φ ε ε → ∀ s t s' t', s'.1 = derivDef_8 ε v (φ s.1) → t'.1 = derivDef_8 ε v (φ t.1) → c s' t' = c s t

def IsCombinatoricsGraphIffPred26 : Prop := CoreArithmeticNs186 fun {d _} _ _ ε => ∀ H : Subgroup (MulAut (Order.CoreArithmeticNs212 (d + 2))), (∀ φ ∈ H, CoreArithmeticNs3616 φ ε ε) →
  ∃ N : ℕ → Subgroup H, Antitone N ∧ (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ φ : H, ConvexMeasureFixedNs φ.1 ε ↔ ∀ j, φ ∈ N j

def IsCombinatoricsGraphEqPred18 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsCombinatoricsGraphExistsPred4 ε → ¬Closed2 ε .univ v → Nonempty (CombinatoricsGraphStruct2 ε v)

end Arithmetic2.MilnorWood.CoreArithmeticNs52
