module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3194
public import Proofs.CoreArithmetic.CoreArithmeticNs3614IndIndicator

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : ConvexMeasureNs2180 B) : Type := D.A ⊕ D.J ⊕ D.J

def polynomial_rings_dvd_of_mvpoly_poly_lem (D : ConvexMeasureNs2180 B) : Q D → B := Sum.elim D.node (Sum.elim D.convexMeasureDef_774 D.convexMeasureDef_774)

def coreArithmeticDef_1098 (D : ConvexMeasureNs2180 B) : Q D → Option D.C := Sum.elim D.val_fld_1856 (Sum.elim (fun j => some (D.val_fld_3616 j)) fun _ => none)

variable {D : ConvexMeasureNs2180 B}

def IsCoreArithmeticExistsPred314 (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, coreArithmeticDef_1098 D q = some i

def MatrixLinearNs622 (H : Finset D.C) (q : Q D) : Prop := IsCoreArithmeticExistsPred314 H q ∨ (q.isLeft ∧ D.pt (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = true)

theorem core_arithmetic_iff_lem_848 (q : Q D) : ¬IsCoreArithmeticExistsPred314 ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem core_arithmetic_iff_lem_148 {H : Finset D.C} {i : D.C} {q : Q D} :
    IsCoreArithmeticExistsPred314 (insert i H) q ↔ coreArithmeticDef_1098 D q = some i ∨ IsCoreArithmeticExistsPred314 H q := by simp [IsCoreArithmeticExistsPred314]

theorem core_arithmetic_iff_lem_488 {i : D.C} {q : Q D} : IsCoreArithmeticExistsPred314 {i} q ↔ coreArithmeticDef_1098 D q = some i := by simp [IsCoreArithmeticExistsPred314]

theorem core_arithmetic_not_lem_2 {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : coreArithmeticDef_1098 D q = some i) :
    ¬IsCoreArithmeticExistsPred314 H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀)
include hD

omit [Fintype B] in
theorem abs_eq_lem_416 (j : D.J) : D.convexMeasureDef_774 j = D.val_fld_816 (D.val_fld_3616 j) := hD.prop_fld_188 _ _ (hD.prop_fld_1060 j)

omit [Fintype B] in
theorem core_arithmetic_not_of_abs_lem {i : D.C} : ∀ {q : Q D}, coreArithmeticDef_1098 D q = some i → polynomial_rings_dvd_of_mvpoly_poly_lem D q = D.val_fld_816 i
  | .inl a, h => hD.prop_fld_188 a i h
  | .inr (.inl j), h => (abs_eq_lem_416 hD j).trans (congrArg D.val_fld_816 (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem core_arithmetic_not_lem_18 {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : coreArithmeticDef_1098 D q = some i) :
    ¬MatrixLinearNs622 H q := by
  rintro (h | ⟨-, h⟩)
  · exact core_arithmetic_not_lem_2 hi hq h
  · rw [core_arithmetic_not_of_abs_lem hD hq, hD.prop_fld_2098] at h
    exact Bool.false_ne_true h

end good

variable (t : CoreArithmeticNs3194 D Z W)

abbrev ComplexAnalyticNs196 : Type := (B → t.MatrixLinearNs380) × (D.J → t.AbelianHeightsNs490)
abbrev MatrixLinearNs1814 : Type := t.MatrixLinearNs380 × t.AbelianHeightsNs490
abbrev CoreArithmeticNs96 : Type := ∀ j, t.Dc j

def core_arithmetic_eq_lem_13762 : Q D → ComplexAnalyticNs196 t → MatrixLinearNs1814 t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.convexMeasureDef_774 j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → MatrixLinearNs1814 t → CoreArithmeticNs96 t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def artinGaloisDef_450 (a : Prop) (q : Q D) (k x : MatrixLinearNs1814 t) (o : CoreArithmeticNs96 t) : ℚ := if a then post t q k o else propIndicator (x = k)

theorem core_arithmetic_eq_lem_14440 {a : Prop} (h : a) (q : Q D) (k x : MatrixLinearNs1814 t) (o : CoreArithmeticNs96 t) : artinGaloisDef_450 t a q k x o = post t q k o :=
  ite_eq_left h

theorem core_arithmetic_eq_lem_25608 {a : Prop} (h : ¬a) (q : Q D) (k x : MatrixLinearNs1814 t) (o : CoreArithmeticNs96 t) : artinGaloisDef_450 t a q k x o = propIndicator (x = k) :=
  ite_eq_right h

def core_arithmetic_le_lem_12 (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → MatrixLinearNs1814 t) (o : CoreArithmeticNs96 t) : ℚ :=
  artinGaloisDef_450 t a q (k ι₀) (x ι₀) o * propIndicator (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem core_arithmetic_eq_lem_9318 {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → MatrixLinearNs1814 t) (o : CoreArithmeticNs96 t) :
    core_arithmetic_le_lem_12 t a q ι₀ k x o = propIndicator (x = k) := by
  rw [core_arithmetic_le_lem_12, core_arithmetic_eq_lem_25608 t h, ← prod_eq_lem_524]
  refine core_arithmetic_eq_lem_7614 ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def coreArithmeticDef_866 (V : Type) (H : Finset D.C) : V ⊕ Q D → ComplexAnalyticNs196 t → MatrixLinearNs1814 t × CoreArithmeticNs96 t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => artinGaloisDef_450 t (IsCoreArithmeticExistsPred314 H q) q (core_arithmetic_eq_lem_13762 t q e) x.1 x.2

def wittSubspaceDef_20 [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → MatrixLinearNs1814 t × CoreArithmeticNs96 t) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (fun _ => 1) (coreArithmeticDef_866 t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def matrixLinearDef_956 (e : ComplexAnalyticNs196 t × (Z₀ → ComplexAnalyticNs196 t)) : ComplexAnalyticNs196 t × (Z₀ → ComplexAnalyticNs196 t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.convexMeasureDef_774 j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.convexMeasureDef_774 j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem core_arithmetic_lt_lem_60 (e : ComplexAnalyticNs196 t × (Z₀ → ComplexAnalyticNs196 t)) : matrixLinearDef_956 t c (matrixLinearDef_956 t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [matrixLinearDef_956, h]
  · cases h : c (D.convexMeasureDef_774 j) <;> simp [matrixLinearDef_956, h]
  · by_cases h : c b = some ι <;> simp [matrixLinearDef_956, h]
  · by_cases h : c (D.convexMeasureDef_774 j) = some ι <;> simp [matrixLinearDef_956, h]

theorem core_arithmetic_eq_lem_1386 (e : ComplexAnalyticNs196 t × (Z₀ → ComplexAnalyticNs196 t)) (q : Q D) :
    core_arithmetic_eq_lem_13762 t q (matrixLinearDef_956 t c e).1 = (c (polynomial_rings_dvd_of_mvpoly_poly_lem D q)).elim (core_arithmetic_eq_lem_13762 t q e.1) fun ι => core_arithmetic_eq_lem_13762 t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [core_arithmetic_eq_lem_13762, matrixLinearDef_956, polynomial_rings_dvd_of_mvpoly_poly_lem, h]
  · cases h : c (D.convexMeasureDef_774 j) <;> simp [core_arithmetic_eq_lem_13762, matrixLinearDef_956, polynomial_rings_dvd_of_mvpoly_poly_lem, h]
  · cases h : c (D.convexMeasureDef_774 j) <;> simp [core_arithmetic_eq_lem_13762, matrixLinearDef_956, polynomial_rings_dvd_of_mvpoly_poly_lem, h]

theorem core_arithmetic_eq_lem_9732 (e : ComplexAnalyticNs196 t × (Z₀ → ComplexAnalyticNs196 t)) (q : Q D) (ι : Z₀) :
    core_arithmetic_eq_lem_13762 t q ((matrixLinearDef_956 t c e).2 ι) = if c (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = some ι then core_arithmetic_eq_lem_13762 t q e.1 else core_arithmetic_eq_lem_13762 t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [core_arithmetic_eq_lem_13762, matrixLinearDef_956, polynomial_rings_dvd_of_mvpoly_poly_lem, h]
  · by_cases h : c (D.convexMeasureDef_774 j) = some ι <;> simp [core_arithmetic_eq_lem_13762, matrixLinearDef_956, polynomial_rings_dvd_of_mvpoly_poly_lem, h]
  · by_cases h : c (D.convexMeasureDef_774 j) = some ι <;> simp [core_arithmetic_eq_lem_13762, matrixLinearDef_956, polynomial_rings_dvd_of_mvpoly_poly_lem, h]

theorem core_arithmetic_eq_lem_22814 (e : ComplexAnalyticNs196 t × (Z₀ → ComplexAnalyticNs196 t)) (q : Q D) {ι : Z₀} (h : c (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = some ι) :
    (fun ι' => core_arithmetic_eq_lem_13762 t q ((matrixLinearDef_956 t c e).2 ι')) =
      Function.update (fun ι' => core_arithmetic_eq_lem_13762 t q (e.2 ι')) ι (core_arithmetic_eq_lem_13762 t q e.1) := by
  funext ι'
  rw [core_arithmetic_eq_lem_9732, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem core_arithmetic_eq_lem_10428 (e : ComplexAnalyticNs196 t × (Z₀ → ComplexAnalyticNs196 t)) (q : Q D) (h : c (polynomial_rings_dvd_of_mvpoly_poly_lem D q) = none) :
    (fun ι' => core_arithmetic_eq_lem_13762 t q ((matrixLinearDef_956 t c e).2 ι')) = fun ι' => core_arithmetic_eq_lem_13762 t q (e.2 ι') := by
  funext ι'
  rw [core_arithmetic_eq_lem_9732, h, ite_eq_right (by simp)]

def coreArithmeticDef_1226 {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → ComplexAnalyticNs196 t)) × ComplexAnalyticNs196 t ≃ ComplexAnalyticNs196 t × G × (Z₀ → ComplexAnalyticNs196 t) where
  toFun h := ((matrixLinearDef_956 t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (matrixLinearDef_956 t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (matrixLinearDef_956 t (c h.2.1) (h.1, h.2.2)).2), (matrixLinearDef_956 t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, core_arithmetic_lt_lem_60]
  right_inv h := by simp only [Prod.mk.eta, core_arithmetic_lt_lem_60]

theorem core_arithmetic_ne_lem_88 (x k : Z₀ → MatrixLinearNs1814 t) (ι : Z₀) (y : MatrixLinearNs1814 t) :
    propIndicator (Function.update x ι y = k) = propIndicator (y = k ι) * propIndicator (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← prod_eq_lem_524, Function.update_eq_iff]

theorem core_arithmetic_ne_lem_130 (x k : Z₀ → MatrixLinearNs1814 t) (ι : Z₀) (y l : MatrixLinearNs1814 t) :
    propIndicator (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      propIndicator (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  core_arithmetic_eq_lem_7614 (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem core_arithmetic_ne_lem_200 (x k : Z₀ → MatrixLinearNs1814 t) (ι : Z₀) (y l : MatrixLinearNs1814 t) :
    propIndicator (Function.update x ι y = Function.update k ι l) = propIndicator (y = l) * propIndicator (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [core_arithmetic_ne_lem_88, Function.update_self]
  exact congrArg _ (core_arithmetic_eq_lem_7614 (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem core_arithmetic_eq_lem_23226 (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → MatrixLinearNs1814 t) (y l : MatrixLinearNs1814 t) (o : CoreArithmeticNs96 t) :
    propIndicator (x ι = k ι) * core_arithmetic_le_lem_12 t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      core_arithmetic_le_lem_12 t a q ι₀ k x o * propIndicator (y = l) := by
  rw [core_arithmetic_le_lem_12, core_arithmetic_le_lem_12, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← prod_eq_lem_524,
    ← prod_eq_lem_524]
  congr 1
  refine core_arithmetic_eq_lem_7614 ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev CoreArithmeticNs2198 : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → ComplexAnalyticNs196 t)

variable (Z₀ W₀) in
abbrev towerBound : Type := (Z₀ × W₀) × (Z₀ → MatrixLinearNs1814 t) × CoreArithmeticNs96 t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → MatrixLinearNs1814 t) (x : towerBound Z₀ W₀ t) : ℚ :=
  propIndicator (q.isLeft → x.1.2 = w) * propIndicator (hz → x.1.1 = ι₀) * core_arithmetic_le_lem_12 t a q ι₀ k x.2.1 x.2.2

def IsAbsPropPred52 (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, CoreArithmeticNs2198 Z₀ W₀ X X₀ t → matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p → ℚ
  | .inl v, h, x => propIndicator (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) (fun ι => core_arithmetic_eq_lem_13762 t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def IsCoreArithmeticEqPred178 (T : ConvexMeasureNs1988 B Z W V X) (l : B → t.MatrixLinearNs380) : (∀ v, X v) → ℚ :=
  T.abelian_heights_le_lem (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : ConvexMeasureNs1988 B Z W V X) (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) : ℚ :=
  propIndicator (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    IsCoreArithmeticEqPred178 t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def IsCoreArithmeticEqPred1650 (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (wt t T T₀ s) (IsAbsPropPred52 t (MatrixLinearNs622 H) (IsCoreArithmeticExistsPred314 H) fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
