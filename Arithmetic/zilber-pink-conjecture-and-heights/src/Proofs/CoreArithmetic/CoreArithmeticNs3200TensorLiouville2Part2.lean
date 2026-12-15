module

public import Proofs.CoreArithmetic.CoreArithmeticNs3200CoreArithmeticNs822Part2
public import Proofs.CoreArithmetic.CoreArithmeticTopNsSymmetryPolynomialRingsMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3200
open MatrixLinearNs110

variable {A : MatrixLinearNs110}

abbrev tensor_liouville_prop_lem_2 (a : MatrixLinearNs62 A) : MatrixLinearNs62 A →₀ ℤ := Finsupp.single a 1

inductive CoreArithmeticNs3698 (A : MatrixLinearNs110) : (MatrixLinearNs62 A →₀ ℤ) → ℝ → Prop
  | neg (t : MatrixLinearNs62 A) : CoreArithmeticNs3698 A (-tensor_liouville_prop_lem_2 t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.IsAbsExistsPred4) :
      CoreArithmeticNs3698 A (tensor_liouville_prop_lem_2 (IsSubmoduleIffPred U (convex_measure_eq_lem_6330 hU))) (-Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 U))
  | add (a b : MatrixLinearNs62 A) : CoreArithmeticNs3698 A (tensor_liouville_prop_lem_2 (a + b) - (tensor_liouville_prop_lem_2 a + tensor_liouville_prop_lem_2 b)) 0
  | sub (a b : MatrixLinearNs62 A) : CoreArithmeticNs3698 A (tensor_liouville_prop_lem_2 a + tensor_liouville_prop_lem_2 b - tensor_liouville_prop_lem_2 (a + b)) 0
  | IsAbsExistsPred156 {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
      CoreArithmeticNs3698 A (tensor_liouville_prop_lem_2 (IsSubmoduleIffPred (IsAbsExistsPred156 g S) (matrix_eq_lem_2464 _ h)) - tensor_liouville_prop_lem_2 (IsSubmoduleIffPred S h))
        (A.tau_2 g S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (matrixMatrixDef_2 g) - matrixLogPrimeDef g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) :
      CoreArithmeticNs3698 A
        (tensor_liouville_prop_lem_2 (IsSubmoduleIffPred (flat S) (matrix_eq_lem_860 _ h)) + tensor_liouville_prop_lem_2 (IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 S) (matrix_eq_lem_2464 _ h))
          - tensor_liouville_prop_lem_2 (IsSubmoduleIffPred S h))
        (A.tau_2 (matrixDef_212 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem core_arithmetic_mem_lem_216 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {U : A.M.Sub Unit} (hU : U ∈ A.IsAbsExistsPred4) :
    (A.act.hom g).app Unit U ∈ A.IsAbsExistsPred4 := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, A.core_arithmetic_eq_lem_21950 g x a hx⟩

def move (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : (MatrixLinearNs62 A →₀ ℤ) →+ (MatrixLinearNs62 A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem core_arithmetic_eq_lem_25482 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (a : MatrixLinearNs62 A) : move g (tensor_liouville_prop_lem_2 a) = tensor_liouville_prop_lem_2 (g • a) :=
  Finsupp.mapDomain_single

theorem CoreArithmeticNs3698.move (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {c : MatrixLinearNs62 A →₀ ℤ} {γ : ℝ} (h : CoreArithmeticNs3698 A c γ) :
    CoreArithmeticNs3698 A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, core_arithmetic_eq_lem_25482] using CoreArithmeticNs3698.neg (g • t)
  | step hU =>
    simpa only [core_arithmetic_eq_lem_25482, core_arithmetic_eq_lem_19082, ConvexMeasureNs210.prop_fld_1460] using CoreArithmeticNs3698.step (core_arithmetic_mem_lem_216 g hU)
  | add a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_25482, MatrixLinearNs62.core_arithmetic_eq_lem_148] using CoreArithmeticNs3698.add (g • a) _
  | sub a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_25482, MatrixLinearNs62.core_arithmetic_eq_lem_148] using CoreArithmeticNs3698.sub (g • a) _
  | IsAbsExistsPred156 hg h =>
    simpa only [map_sub, core_arithmetic_eq_lem_25482, core_arithmetic_eq_lem_19082, CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674, matrix_eq_lem_1976, ConvexMeasureNs210.prop_fld_1460]
      using CoreArithmeticNs3698.IsAbsExistsPred156 hg (convex_measure_mem_lem_258 g h)
  | cut h =>
    simpa only [map_sub, map_add, core_arithmetic_eq_lem_25482, core_arithmetic_eq_lem_19082, CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674, CoreArithmeticNs170.Hom.matrix_fld_26, matrix_eq_lem_1976]
      using CoreArithmeticNs3698.cut (convex_measure_mem_lem_258 g h)

def CoreArithmeticNs1118 (A : MatrixLinearNs110) : Type 1 := {r : (MatrixLinearNs62 A →₀ ℤ) × ℝ // CoreArithmeticNs3698 A r.1 r.2}

instance : SMul (SchemesCurvesNs400 CombinatoricsGraphNs16) (CoreArithmeticNs1118 A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem ideal_eq_lem_112 (c : MatrixLinearNs62 A →₀ ℤ) : move 1 c = c := by
  simp [move]

theorem move_mul (g h : SchemesCurvesNs400 CombinatoricsGraphNs16) (c : MatrixLinearNs62 A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, mul_smul]
  rfl

instance : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) (CoreArithmeticNs1118 A) where
  one_smul _ := Subtype.ext (Prod.ext (ideal_eq_lem_112 _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toPolynomialRingsNs712 : (MatrixLinearNs62 A →₀ ℤ) →+ PolynomialRingsNs712 A := (Finsupp.linearCombination ℤ matrixLinearDef_1292).toAddMonoidHom

theorem core_arithmetic_eq_lem_22404 (a : MatrixLinearNs62 A) : toPolynomialRingsNs712 (tensor_liouville_prop_lem_2 a) = matrixLinearDef_1292 a :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem CoreArithmeticNs3698.abs_eq_lem_754 {c : MatrixLinearNs62 A →₀ ℤ} {γ : ℝ} (h : CoreArithmeticNs3698 A c γ) : CoreArithmeticNs374 (toPolynomialRingsNs712 c) γ := by
  cases h with
  | neg t => simpa only [map_neg, core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.mvpoly_poly_eq_lem_14 t
  | step hU => simpa only [core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.core_arithmetic_eq_lem_5888 (CoreArithmeticNs822.matrix_linear_eq_lem_192 hU)
  | add a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_22404, sub_self] using CoreArithmeticNs374.mvpoly_poly_eq_lem_20 (A := A)
  | sub a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_22404, sub_self] using CoreArithmeticNs374.mvpoly_poly_eq_lem_20 (A := A)
  | IsAbsExistsPred156 hg h => simpa only [map_sub, core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.polynomial_rings_le_of_nat_deg_lem (CoreArithmeticNs112.IsAbsExistsPred156 hg h)
  | cut h => simpa only [map_sub, map_add, core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.polynomial_rings_le_of_nat_deg_lem (CoreArithmeticNs112.core_arithmetic_prop_lem_2 h)

def coeffDef_2 (r : CoreArithmeticNs1118 A) : MatrixLinearNs62 A →₀ ℤ := r.1.1

theorem combinatorics_graph_eq_lem_6112 (n n' : CoreArithmeticNs1118 A →₀ ℕ) :
    CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 (n + n') = CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n + CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem combinatorics_graph_eq_lem_618 (r : CoreArithmeticNs1118 A) (k : ℕ) :
    CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 (Finsupp.single r k) = k • coeffDef_2 r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem abs_eq_lem_786 (n : CoreArithmeticNs1118 A →₀ ℕ) :
    CoreArithmeticNs374 (toPolynomialRingsNs712 (CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [CoreArithmeticTopNs.polynomial_rings_mem_lem_2] using CoreArithmeticNs374.mvpoly_poly_eq_lem_20 (A := A)
  | add n n' hn hn' =>
    rw [combinatorics_graph_eq_lem_6112, map_add, Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring]
    exact hn.add hn'
  | single r k =>
    rw [combinatorics_graph_eq_lem_618, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.abs_eq_lem_754.polynomial_rings_eq_zero_lem_4 k

def CoreArithmeticNs3942 (c : MatrixLinearNs62 A →₀ ℤ) : Prop := ∃ n, CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n = c

theorem CoreArithmeticNs3698.core_arithmetic_eq_lem_5522 {c : MatrixLinearNs62 A →₀ ℤ} {γ : ℝ} (h : CoreArithmeticNs3698 A c γ) : CoreArithmeticNs3942 c :=
  ⟨Finsupp.single (⟨(c, γ), h⟩ : CoreArithmeticNs1118 A) 1, (combinatorics_graph_eq_lem_618 _ 1).trans (one_smul _ _)⟩

theorem CoreArithmeticNs3942.add {c c' : MatrixLinearNs62 A →₀ ℤ} (h : CoreArithmeticNs3942 c) (h' : CoreArithmeticNs3942 c') : CoreArithmeticNs3942 (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', combinatorics_graph_eq_lem_6112 n n'⟩

theorem abs_eq_lem_890 (a : MatrixLinearNs62 A) : CoreArithmeticNs3942 (tensor_liouville_prop_lem_2 a) := by
  refine MatrixLinearNs62.propIndicator (fun ι _ S h => ?_) a
  refine convex_measure_prop_of_matrix_lem_42 (P := fun ι _ S => ∀ h : A.ConvexMeasureNs104 S, CoreArithmeticNs3942 (tensor_liouville_prop_lem_2 (IsSubmoduleIffPred S h)))
    (fun U hU _ => (CoreArithmeticNs3698.step hU).core_arithmetic_eq_lem_5522) ?_ ?_ ?_ ?_ h h
  · intro ι κ _ _ S S' hS hS' ih ih' _
    have e := (CoreArithmeticNs3698.add (IsSubmoduleIffPred S hS) (IsSubmoduleIffPred S' hS')).core_arithmetic_eq_lem_5522.add ((ih hS).add (ih' hS'))
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ e S hS ih h'
    rw [core_arithmetic_eq_lem_20480 e hS h']
    exact ih hS
  · intro ι κ _ _ g S hS hg ih _
    have e := (CoreArithmeticNs3698.IsAbsExistsPred156 hg hS).core_arithmetic_eq_lem_5522.add (ih hS)
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ S hS ih
    have e := (CoreArithmeticNs3698.cut hS).core_arithmetic_eq_lem_5522.add (ih hS)
    rw [sub_add_cancel] at e
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa only [add_neg_cancel_right] using
        e.add (CoreArithmeticNs3698.neg (IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 S) (matrix_eq_lem_2464 _ hS))).core_arithmetic_eq_lem_5522
    · simpa only [add_neg_cancel_comm] using
        e.add (CoreArithmeticNs3698.neg (IsSubmoduleIffPred (flat S) (matrix_eq_lem_860 _ hS))).core_arithmetic_eq_lem_5522

theorem sum_eq_lem_276 (A : MatrixLinearNs110) : ∃ f : MatrixLinearNs62 A → ℝ, (∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) a, f (g • a) = f a) ∧
    ∃ φ : (MatrixLinearNs62 A →₀ ℤ) →+ ℝ, (∀ a, φ (tensor_liouville_prop_lem_2 a) = f a) ∧ ∀ c γ, CoreArithmeticNs3698 A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hinv⟩ := CoreArithmeticTopNs.combinatorics_graph_le_lem_2796 (G := SchemesCurvesNs400 CombinatoricsGraphNs16) SchemesCurvesNs400.convex_measure_le_lem_2748
    (coeffDef_2 (A := A)) (fun r => r.1.2)
    (fun g _ _ => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => CoreArithmeticNs374.convex_measure_le_lem_44 (by simpa [hn] using abs_eq_lem_786 n))
    abs_eq_lem_890 fun b => (CoreArithmeticNs3698.neg b).core_arithmetic_eq_lem_5522
  refine ⟨f, hinv, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, ?_⟩
  intro c γ h
  simpa [Finsupp.linearCombination_apply, zsmul_eq_mul, coeffDef_2] using hf (⟨(c, γ), h⟩ : CoreArithmeticNs1118 A)

end PlacedTensorLiouville.CoreArithmeticNs3200
