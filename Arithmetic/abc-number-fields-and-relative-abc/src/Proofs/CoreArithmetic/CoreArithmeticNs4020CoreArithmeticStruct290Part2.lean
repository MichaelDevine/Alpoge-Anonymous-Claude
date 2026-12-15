import Proofs.CoreArithmetic.CoreArithmeticNs4020SourceCoreArithmeticNs2644Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

def CoreArithmeticStruct290 : Prop := ∀ {Γ Δ Θ : Type} {T : towerBound → Γ} {Z : towerBound → Δ} {E : towerBound → Θ},
    Indep T Z → Loc E →
  ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g T = T ∧ Indep (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) T) Z

def CoreArithmeticNs2856 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n : ℕ}
    {lam η e : ℝ} {Γ Δ : Type}
  (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η) {Z : towerBound → Γ} {T : towerBound → Δ} {y : S.W.M.F} {r : CoreArithmeticNs632.M.F}, Loc Z → Loc T →
      ConvexMeasureConeNs2 T y →
  (∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → dist r (S.convexMeasureDef_4 (g • y)) ≤ e) → dist r (S.convexMeasureDef_4 (absDef_484 Z y)) ≤ e

def IsPrimeEqPred96 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (towerBound → Γ) → W.M.F} {Z : towerBound → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x →
      ConvexMeasureStruct116 y → ConvexMeasureConeNs2 Z z →
  IsConvexMeasureLePred118 a x y → ConvexMeasureNs250 b y Z f z → ConvexMeasureNs250 (2 * a + 2 * b) x Z f z

def CoreArithmeticNs1088 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l), CoreArithmeticNs2644 p n l (convexMeasureDef_858 η l) (convexMeasureDef_912 η l) t J →
      MatrixLinearNs370.ConvexMeasureNs1122 p η l → j < n →
  1 ≤ ρ → CoreArithmeticStruct476 l (convexMeasureDef_858 η l) (convexMeasureDef_912 η l) t (convexMeasureDef_394 (L.G j)) (L.G j) (L.q j) ∧
    ConvexMeasureStruct116 (exp_le_of_measurable_lem W l fun E => ρ • L.q j E) ∧ Le (exp_le_of_measurable_lem W l fun E => ρ • L.q j E) fun E =>
            l • L.G (j + 1) E

def CombinatoricsGraphNs88 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η' l), CoreArithmeticNs2644 p n l (convexMeasureDef_858 η l) (convexMeasureDef_912 η l) t J →
      MatrixLinearNs370.ConvexMeasureNs1122 p η l →
  MatrixLinearNs370.ConvexMeasureNs1122 p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, CoreArithmeticStruct476 l (convexMeasureDef_858 η l) (convexMeasureDef_912 η l) t (L.G (j + 1)) (L.G j) q ∧
      Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def CoreArithmeticNs1102 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    (θ : ℝ≥0)
  {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, IsZmodEqPred12 θ y y' y₄

def CoreArithmeticNs2464 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : ConvexMeasureNs1340 W (j + 1)} {x' y' : ConvexMeasureNs1340 W j}, 7 ≤ p → CoreArithmeticStruct476 l θ R t x x' q → Eqv y → Eqv y' →
      IsZmodEqPred12 θ y y' y₄ →
  0 ≤ t → (∀ E E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂) → norm_integral_eq_of_measurable_lem (absDef_564 (zmodDef_208 θ y y' E E₂)) ≤ π) →
  (IsConvexMeasureLePred118 d (fun E => l • x E) y → IsConvexMeasureLePred118 d (fun E => l • x' E) y' →
      IsConvexMeasureLePred118 (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (IsConvexMeasureLePred118 d y (fun E => l • x E) → IsConvexMeasureLePred118 d y' (fun E => l • x' E) →
      IsConvexMeasureLePred118 (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def CoreArithmeticNs3414 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {d η η' ν : ℝ}
  {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l) {y : ConvexMeasureNs1340 W j}, MatrixLinearNs370.ConvexMeasureNs1122 p η l →
      MatrixLinearNs370.ConvexMeasureNs1122 p η' l →
  j * absDef_16 η ≤ 1 → j * absDef_16 η' ≤ 1 → Eqv y → IsConvexMeasureLePred118 d (fun E => l • L'.G j E) y →
      (IsConvexMeasureLePred118 d y fun E => l • L.G j E) →
  (∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (y E)) ≤ ν) → ∀ E, MatrixLinearNs1134 E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (absDef_16 η - absDef_16 η')) + (d + ν) * (4 * l + (d + ν))

def IsPrimeEqPred74 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x x' : ConvexMeasureNs1340 W j},
  ConvexMeasureStruct116 x → (Le x fun E => c • IsMvpolyPolyIdealEqZeroPred12 W E) → ConvexMeasureStruct116 x' → ∀ A₁ A₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) → ∀ s : ℤ,
  pre c x (mvpolyPolyDef_42 A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) ⊞₂
        (x (mvpolyPolyDef_42 (zmodZmodDef_138 p j ∘ A₁) (zmodZmodDef_138 p j ∘ A₂) s) ⊞₂ x' (zmodZmodDef_138 p j ∘ A₂))

def IsPrimeEqPred72 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x : ConvexMeasureNs1340 W j},
  ConvexMeasureStruct116 x → (Le x fun E => c • IsMvpolyPolyIdealEqZeroPred12 W E) →
  ConvexMeasureStruct116 (pre c x) ∧ Le (pre c x) (fun E => c • IsMvpolyPolyIdealEqZeroPred12 W E) ∧ ∀ x', ConvexMeasureStruct116 x' → Le x x' →
          Le (pre c x) (pre c x')

def IsPrimeLePred72 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t : ℝ}
  {x q : ConvexMeasureNs1340 W (j + 1)} {x' : ConvexMeasureNs1340 W j}, 7 ≤ p → θ + R = 3 * l → CoreArithmeticStruct476 l θ R t x x' q →
  CoreArithmeticStruct476 l θ R t (convexMeasureDef_394 x) (convexMeasureDef_394 x') (pre R q)

def IsPrimeLePred50 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    {l R ρ : ℝ≥0} {q : ConvexMeasureNs1340 W j},
  l ≤ ρ * R → ConvexMeasureStruct116 q → ∀ E, MatrixLinearNs1134 E → exp_le_of_measurable_lem W l (fun E => ρ • pre R q E) E =
      pre l (exp_le_of_measurable_lem W l fun E => ρ • q E) E

def IsPrimeZmodEqPred2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {η : ℝ}
  {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) (E : towerBound → ZMod (p ^ j)), MatrixLinearNs1134 E → IsAbsPropPred L j j E = IsMvpolyPolyIdealEqZeroPred12 W E

def CoreArithmeticNs2458 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
    {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l), CoreArithmeticNs2644 p n l (convexMeasureDef_858 η l) (convexMeasureDef_912 η l) t J →
      MatrixLinearNs370.ConvexMeasureNs1122 p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, CoreArithmeticStruct476 l (convexMeasureDef_858 η l) (convexMeasureDef_912 η l) t (IsAbsPropPred L (i + 1) (j + 1)) (IsAbsPropPred L i j) q ∧
    ConvexMeasureStruct116 (exp_le_of_measurable_lem W l fun E => ρ • q E) ∧ Le (exp_le_of_measurable_lem W l fun E => ρ • q E) fun E =>
            l • IsAbsPropPred L i (j + 1) E

def CoreArithmeticNs1570 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
    {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F}, SchemesCurvesNs10 Z x a j m J → ∃ Y : ConvexMeasureNs1340 W j,
      IsCoreArithmeticEqPred1442 Z x a l Y

def CoreArithmeticNs722 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : ConvexMeasureNs1340 W j},
      CoreArithmeticNs2644 p n l θ R t J → j ≤ n →
  SchemesCurvesNs10 Z x a j m J → IsCoreArithmeticEqPred1442 Z x a l Y → ConvexMeasureNs2114 Z x a j m J d → ∀ V : towerBound → ℤ, Indep V Z →
      (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, MatrixLinearNs1134 E → card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ V ω) ≤ J⁻¹ ^ 4 → dist (coreArithmeticDef_2774 Z x a l V) (Y E) ≤ d + 1

def CoreArithmeticNs516 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : ConvexMeasureNs1340 W j},
      CoreArithmeticNs2644 p n l θ R t J → j ≤ n →
  SchemesCurvesNs10 Z x a j m J → IsCoreArithmeticEqPred1442 Z x a l Y → ConvexMeasureNs2114 Z x a j m J d → IsConvexMeasureLePred118 (d + 1) Y fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E

def IsPrimeZmodLePred4 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : ConvexMeasureNs1340 W j},
      CoreArithmeticNs2644 p n l θ R t J → j ≤ n →
  SchemesCurvesNs10 Z x a j m J → IsCoreArithmeticEqPred1442 Z x a l Y → ConvexMeasureStruct116 r → (Le r fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E) → CoreArithmeticNs3500 Z x a r d →
      IsConvexMeasureLePred118 (d + 1) r Y

def IsPrimeZmodLePred14 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : ConvexMeasureNs1340 W j},
      CoreArithmeticNs2644 p n l θ R t J →
  j ≤ n → SchemesCurvesNs10 Z x a j m J → IsCoreArithmeticEqPred1442 Z x a l Y → ConvexMeasureStruct116 q → 1 ≤ ρ →
      (∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (q E) ≤ 2 * ρ * l * t) →
  ConvexMeasureStruct116 (exp_le_of_measurable_lem W l q) → AbsStruct68 Z x a q m J d → (∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (Y E)) ≤ ν) →
  IsConvexMeasureLePred118 (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (exp_le_of_measurable_lem W l q)

def IsPrimeZmodNePred2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
    {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : towerBound → ZMod Q} {a : W.M.F} {y : ConvexMeasureNs1340 W j},
      CoreArithmeticNs2644 p n l θ R t J → j ≤ n →
  SchemesCurvesNs10 X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) →
  ConvexMeasureNs2114 X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : ConvexMeasureNs1340 W j) (c : ℝ), Eqv r → Le r (fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E) → IsConvexMeasureLePred118 c r (fun E => ρ • y E) →
    CoreArithmeticNs3500 X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : ConvexMeasureNs1340 W j) (b : ℝ), IsConvexMeasureLePred118 b y q → AbsStruct68 X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def CoreArithmeticNs1022 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0} {t J η : ℝ}
  {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain2 n q)
  {I : Finset CombinatoricsGraphNs16},
  CoreArithmeticNs2644 p n l θ R t J → MatrixLinearNs370.ConvexMeasureNs1122 p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
      (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  WittSubspaceWeightNs2 L c I 0 (zmodDef_76 η l • IsMvpolyPolyIdealEqZeroPred12 W fun ω (i : Fin n) => c.X i ω)

def IsPrimeMemPred20 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {σ Γ : Type}
    [Fintype σ] [DecidableEq σ]
  {Z : σ → towerBound → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, CombinatoricsGraphNs454 Z →
      (∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α)) → i ∈ s →
  core_arithmetic_prop_lem_1546 s x = x i ⊞₂ core_arithmetic_prop_lem_1546 (s.erase i) x

def IsPrimeInjZmodLePred : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {c : Fin k → ℤ} {E : towerBound → ZMod (p ^ n)} {Z : towerBound → Δ}
  {y : Fin k → W.M.F},
  MatrixLinearNs370.ConvexMeasureNs1122 p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → MatrixLinearNs1134 E → Indep E Z →
      (∀ v, ConvexMeasureConeNs2 Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), IsConvexMeasureExistsPred82 p c (fun v => α • (L.G j).up n E ⊞₂ y v) s =
      ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ IsConvexMeasureExistsPred82 p c y s

def IsPrimeInjZmodLePred2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {c : Fin k → ℤ} {E₁ E₂ : towerBound → ZMod (p ^ n)} {Z : towerBound → Δ}
  {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, MatrixLinearNs370.ConvexMeasureNs1122 p η l → j < n → 3 ≤ k →
      (Function.Injective fun i => (c i : ZMod p)) →
  MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z → (∀ v, ConvexMeasureConeNs2 Z (y v)) →
  (∀ s, x s = zmodDef_76 η l • (L.G (j + 1)).up n (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ zmodDef_76 η l • (L.G j).up n E₂) → ∀ s : ℤ,
  IsConvexMeasureExistsPred82 p c (fun v => x (c v) ⊞₂ y v) s = IsConvexMeasureExistsPred82 p c (fun v => x (c v)) s ⊞₂ IsConvexMeasureExistsPred82 p c y s ∧
    dist (IsConvexMeasureExistsPred82 p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2

def zmodZmodDef_258 {N n : ℕ} (E : towerBound → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : towerBound → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def CoreArithmeticNs3904 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n k : ℕ}
    {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {c : Fin k → ℤ} {E : towerBound → Fin (n + 1) → ZMod (p ^ n)}
  {Z : towerBound → Δ}
  {y : Fin k → W.M.F} (i : Fin n), MatrixLinearNs370.ConvexMeasureNs1122 p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → MatrixLinearNs1134 E → Indep E Z → (∀ v, ConvexMeasureConeNs2 Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p c (fun v => IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i (c v)) ⊞₂ y v) 0)
    (IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p c y 0) ≤ 2 / t

def CoreArithmeticNs2918 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain2 n q)
  {I : Finset CombinatoricsGraphNs16}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : towerBound → Fin (n + 1) → ZMod (p ^ n)}, CoreArithmeticNs2644 p n l θ R t J →
      MatrixLinearNs370.ConvexMeasureNs1122 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) →
      ConvexMeasureConeNs2 (IsPrimeLePred116 I) u →
  WittSubspaceWeightNs2 L c I δ u → (v : ℝ) ≤ J ^ 40 → MatrixLinearNs1134 E → Indep E (IsPrimeLePred116 I) →
  dist (IsConvexMeasureLePred18 L n (zmodZmodDef_258 (fun ω a => E ω a + matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (IsConvexMeasureLePred18 L n (zmodZmodDef_258 E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def CombinatoricsGraphNs634 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n k : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain2 n q)
  {I : Finset CombinatoricsGraphNs16}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), CoreArithmeticNs2644 p n l θ R t J → MatrixLinearNs370.ConvexMeasureNs1122 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 →
      (∀ i ≤ n, c.name i ∈ I) → ConvexMeasureConeNs2 (IsPrimeLePred116 I) u →
  WittSubspaceWeightNs2 L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) →
      (Function.Injective fun a => (v a : ZMod p)) →
  ConvexMeasureConeNs2 (IsPrimeLePred116 I) ((k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    WittSubspaceWeightNs2 L c I (δ + 2) ((k : ℝ≥0)⁻¹ • IsConvexMeasureExistsPred82 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def CoreArithmeticNs2702 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)]
  (c : Chain2 n q) {I : Finset CombinatoricsGraphNs16}
  {u : W.M.F}, CoreArithmeticNs2644 p n l θ R t J → MatrixLinearNs370.ConvexMeasureNs1122 p η l →
      (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → ConvexMeasureConeNs2 (IsPrimeLePred116 I) u → WittSubspaceWeightNs2 L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J →
      ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ IsPrimeLePred116 (insert (c.name n) I) = c.X i →
  ConvexMeasureNs2114 (IsPrimeLePred116 (insert (c.name n) I)) x ((l / zmodDef_76 η l) • u) (n - i) m J (4 * n * e) ∧
    CoreArithmeticNs3500 (IsPrimeLePred116 (insert (c.name n) I)) x ((l / zmodDef_76 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end Arithmetic2.E.CoreArithmeticNs4020
