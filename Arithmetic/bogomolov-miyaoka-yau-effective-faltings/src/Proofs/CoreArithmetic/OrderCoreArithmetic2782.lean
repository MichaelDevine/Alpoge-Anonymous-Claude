import Mathlib

noncomputable section

open Set Filter Topology Equiv

namespace Arithmetic2.MilnorWood.Order

def coreArithmeticDef_2782 {T : Type} (c : T → T → ℝ) (r s t : T) : ℝ := c r s + c s t + c t r

def IsNormAbsSumEqZeroPred {T : Type} (c : T → T → ℝ) : Prop := ∀ (k : ℕ) (x : Fin k → T) (v : Fin k → ℂ), ∑ i, v i = 0 →
  4 * Real.pi * |∑ i, ∑ j, c (x i) (x j) * (v i).re * (v j).im| ≤ (∑ i, ‖v i‖) ^ 2

structure AbsStruct70 {T : Type} (c : T → T → ℝ) : Prop where
  anti : ∀ s t, c s t = -c t s
  bound : ∀ r s t, |coreArithmeticDef_2782 c r s t| ≤ 1 / 2
  measurable_det_deriv_subset_lem : IsNormAbsSumEqZeroPred c

def CoreArithmeticNs132 : Prop := ∀ (k : ℕ) (v : Fin k → ℂ), ∑ i, v i = 0 →
  2 * Real.pi * |∑ j, ∑ i with i < j, (star (v i) * v j).im| ≤ (∑ i, ‖v i‖) ^ 2

def CoreArithmeticStruct236 : Prop := ∀ (T : Type) [LinearOrder T] (z : T ≃o T), (∀ s t, ∃ n : ℕ, t < z^[n] s) →
  ∃ c : T → T → ℝ, AbsStruct70 c ∧ (∀ s t, c s (z t) = c s t + 1) ∧
    ∀ g : T → T, StrictMono g → (∀ t, g (z t) = z (g t)) → ∀ s t, c (g s) (g t) = c s t

def coreArithmeticDef_2784 {Γ : Type} [Group Γ] (W : Γ → ℤ) (g h : Γ) : ℤ := W g + W (g⁻¹ * h) - W h

structure CoreArithmeticStruct516 {Γ : Type} [Group Γ] (W : Γ → ℤ) (δ : Γ) : Prop where
  inv : ∀ g, W g⁻¹ = -W g
  unit : ∀ g h, g ≠ 1 → h ≠ 1 → g ≠ h → coreArithmeticDef_2784 W g h = 1 ∨ coreArithmeticDef_2784 W g h = -1
  least : ∀ g, g ≠ 1 → g ≠ δ → coreArithmeticDef_2784 W δ g = 1
  ideal_prop_of_prime_spectrum_val_lem_2 : ∀ g ∉ Subgroup.zpowers δ, ∀ h ∉ Subgroup.zpowers δ, ∃ n : ℕ, coreArithmeticDef_2784 W (δ ^ n * g) h = 1

def CoreArithmeticStruct120 : Prop := ∀ (Γ : Type) [Group Γ] (W : Γ → ℤ) (δ : Γ), CoreArithmeticStruct516 W δ →
  ∃ c : {g // g ∉ Subgroup.zpowers δ} → {g // g ∉ Subgroup.zpowers δ} → ℝ, AbsStruct70 c ∧
    (∀ s t t', t'.1 = δ⁻¹ * t.1 * δ → c s t' = c s t + 1) ∧ ∀ φ : MulAut Γ, φ δ = δ → (∀ g, W (φ g) = W g) →
      ∀ s t s' t', s'.1 = φ s.1 → t'.1 = φ t.1 → c s' t' = c s t

abbrev CoreArithmeticNs212 (d : ℕ) : Type := PresentedGroup (range fun i : Fin d => FreeGroup.of i * FreeGroup.of i)

variable {d : ℕ}

def gen (i : Fin d) : CoreArithmeticNs212 d := PresentedGroup.of i

def abs_sum_exists_of_deg_lem (l : List (Fin d)) : CoreArithmeticNs212 d := (l.map gen).prod

def PolynomialRingsNs6 (l : List (Fin d)) : Prop := l.IsChain (· ≠ ·)

def matrix_linear_eq_lem_192 : Option (Fin d) → Option (Fin d) → ℤ
  | some a, some b => Int.sign (((b : ℕ) : ℤ) - (a : ℕ))
  | _, _ => 0

def coreArithmeticDef_2112 : List (Fin d) → ℤ
  | a :: b :: l => matrix_linear_eq_lem_192 (some a) (some b) + coreArithmeticDef_2112 (b :: l)
  | _ => 0

def coreArithmeticDef_330 (g : CoreArithmeticNs212 d) : ℤ := coreArithmeticDef_2112 (Classical.epsilon fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g)

def coreArithmeticDef_36 (P : Finset (Fin d)) : CoreArithmeticNs212 d := abs_sum_exists_of_deg_lem ((List.finRange d).filter (· ∈ P))

def DyadicSignedPlaquetteExpansion : Prop := ∀ (d : ℕ) (g : CoreArithmeticNs212 d), ∃! l, PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g

def MatrixLinearNs118 : Prop := ∀ d : ℕ, (∀ l : List (Fin d), PolynomialRingsNs6 l → coreArithmeticDef_330 (abs_sum_exists_of_deg_lem l) = coreArithmeticDef_2112 l) ∧
  (∀ u v : List (Fin d), coreArithmeticDef_2112 (u ++ v) = coreArithmeticDef_2112 u + matrix_linear_eq_lem_192 u.getLast? v.head? + coreArithmeticDef_2112 v) ∧
  (∀ g : CoreArithmeticNs212 d, coreArithmeticDef_330 g⁻¹ = -coreArithmeticDef_330 g) ∧
  (∀ l l' : List (Fin d), ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a) ∧
  ∀ u v w : List (Fin d), PolynomialRingsNs6 (u ++ v) → PolynomialRingsNs6 (u ++ w) → (∀ a, v.head? = some a → w.head? ≠ some a) →
    coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem (u ++ v)) (abs_sum_exists_of_deg_lem (u ++ w)) =
      matrix_linear_eq_lem_192 u.getLast? v.head? + matrix_linear_eq_lem_192 v.head? w.head? - matrix_linear_eq_lem_192 u.getLast? w.head?

def IsCoreArithmeticExistsPred2 : Prop := ∀ (d : ℕ) (g : CoreArithmeticNs212 (d + 2)), ∀ h ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d + 2) Finset.univ),
  ∃ n : ℕ, coreArithmeticDef_2784 coreArithmeticDef_330 (coreArithmeticDef_36 Finset.univ ^ n * g) h = 1

def IsCoreArithmeticEqPred12 : Prop := ∀ d : ℕ, CoreArithmeticStruct516 (coreArithmeticDef_330 (d := d + 2)) (coreArithmeticDef_36 Finset.univ)

def IsCoreArithmeticNePred12 : Prop := ∀ (d : ℕ) (P : Finset (Fin d)),
  (P.Nonempty → P ≠ Finset.univ → coreArithmeticDef_36 P ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d) Finset.univ)) ∧
  ((∀ p ∈ P, ∀ q ∉ P, p < q) → coreArithmeticDef_36 Finset.univ = coreArithmeticDef_36 P * coreArithmeticDef_36 Pᶜ)

def IsCoreArithmeticEqPred504 (a b : Fin d) (φ : MulAut (CoreArithmeticNs212 d)) : Prop := (b : ℕ) = a + 1 ∧ φ (gen a) = gen b ∧
  φ (gen b) = gen b * gen a * gen b ∧ ∀ i, i ≠ a → i ≠ b → φ (gen i) = gen i

def ConvexMeasureNs256 (π : Perm (Fin d)) (φ : MulAut (CoreArithmeticNs212 d)) : Prop := ∀ p, φ (gen p) =
  (coreArithmeticDef_36 {q | π p < q ∧ π⁻¹ q < p})⁻¹ * gen (π p) * coreArithmeticDef_36 {q | π p < q ∧ π⁻¹ q < p}

def IsCoreArithmeticExistsPred336 : Prop := ∀ (d : ℕ) (a b : Fin d), ((b : ℕ) = a + 1 → ∃ φ, IsCoreArithmeticEqPred504 a b φ) ∧ ∀ φ, IsCoreArithmeticEqPred504 a b φ →
  (∀ P : Finset (Fin d), (b ∈ P → a ∈ P) → φ (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map (swap a b).toEmbedding)) ∧
  ∀ π ψ, π⁻¹ a < π⁻¹ b → ConvexMeasureNs256 π ψ → ConvexMeasureNs256 (swap a b * π) (φ * ψ)

def IsCoreArithmeticEqPred2000 : Prop := ∀ (d : ℕ) (a b : Fin d) (φ : MulAut (CoreArithmeticNs212 d)), IsCoreArithmeticEqPred504 a b φ → ∀ g, coreArithmeticDef_330 (φ g) = coreArithmeticDef_330 g

def IsCoreArithmeticLtPred90 : Prop := ∀ (d : ℕ) (P : Perm (Fin d) → Prop), P 1 →
  (∀ (π : Perm (Fin d)) (a b : Fin d), (b : ℕ) = a + 1 → π⁻¹ a < π⁻¹ b → P π → P (swap a b * π)) → ∀ π, P π

def IsCoreArithmeticLtPred52 (π π' : Perm (Fin d)) : Prop := ∀ p q, p < q → π q < π p → π' (π q) < π' (π p)

def IsConvexMeasureMemPred10 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (CoreArithmeticNs212 d),
  (∀ π π', IsCoreArithmeticLtPred52 π π' → lift (π' * π) = lift π' * lift π) ∧ (∀ π g, coreArithmeticDef_330 (lift π g) = coreArithmeticDef_330 g) ∧
  ∀ (π : Perm (Fin d)) (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
    lift π (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map π.toEmbedding)

def IsCoreArithmeticEventuallyPred {G : Type} [Group G] (N : ℕ → Subgroup G) : Prop :=
  (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ g ≠ (1 : G), ∀ᶠ j in atTop, g ∉ N j

def IsCoreArithmeticExistsPred18 : Prop := ∀ d : ℕ, ∃ N : ℕ → Subgroup (MulAut (CoreArithmeticNs212 d)), IsCoreArithmeticEventuallyPred N

structure CoreArithmeticStruct6 (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : IsCoreArithmeticEventuallyPred N
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  val_fld_2056 : AbsStruct70 c
  matrix_eq_lem_1508 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  z : Perm T
  val_exists_lem_30 : ∀ (g : G) t, z (g • t) = g • z t
  prop_fld_238 : ∀ s t, c s (z t) = c s t + 1
  lift : Perm (Fin d) → G
  lift_mul : ∀ π π', IsCoreArithmeticLtPred52 π π' → lift (π' * π) = lift π' * lift π
  low : Finset (Fin d) → T
  high : Finset (Fin d) → T
  prop_fld_2290 : ∀ P : Finset (Fin d), P.Nonempty → P ≠ Finset.univ →
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π • low P = low (P.map π.toEmbedding)) ∧
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, p < q → π p < π q) → lift π • high P = high (P.map π.toEmbedding)) ∧
    ((∀ p ∈ P, ∀ q ∉ P, q < p) → high P = low P) ∧ ((∀ p ∈ P, ∀ q ∉ P, p < q) → high P = z (low P))

attribute [instance] CoreArithmeticStruct6.grp CoreArithmeticStruct6.act

def IsCoreArithmeticEqPred1008 : Prop := ∀ d : ℕ, Nonempty (CoreArithmeticStruct6 (d + 2))

def IsCoreArithmeticNeZeroPred26 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G) : Prop :=
  (∀ x, K x x = 1) ∧ ∀ x, ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'

def CoreArithmeticStruct136 : Prop := ∀ (B G F : Type) [TopologicalSpace B] [Group G] [MulAction G F] [Nonempty F]
  (K : B → B → G), IsCoreArithmeticNeZeroPred26 K → ∃ t : TopologicalSpace (B × F), @IsCoveringMap (B × F) B t _ Prod.fst ∧
    ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)

end Arithmetic2.MilnorWood.Order
