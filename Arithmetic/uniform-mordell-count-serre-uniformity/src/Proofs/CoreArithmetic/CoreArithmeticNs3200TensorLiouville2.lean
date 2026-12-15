module

public import Proofs.CoreArithmetic.CoreArithmeticNs3200CoreArithmeticNs822
public import Proofs.CombinatoricsGraph.CoreArithmeticTopNsSymmetryPolynomialRingsMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMono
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
      {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : CoreArithmeticNs3698 A (tensor_liouville_prop_lem_2 (IsSubmoduleIffPred (IsAbsExistsPred156 g S) (matrix_eq_lem_2464 _ h)) - tensor_liouville_prop_lem_2 (IsSubmoduleIffPred S h))
        (A.tau_2 g S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (matrixMatrixDef_2 g) - matrixLogPrimeDef g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) :
      CoreArithmeticNs3698 A (tensor_liouville_prop_lem_2 (IsSubmoduleIffPred (flat S) (matrix_eq_lem_860 _ h)) + tensor_liouville_prop_lem_2 (IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 S) (matrix_eq_lem_2464 _ h)) - tensor_liouville_prop_lem_2 (IsSubmoduleIffPred S h))
        (A.tau_2 (matrixDef_212 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem core_arithmetic_mem_lem_216 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {U : A.M.Sub Unit} (hU : U ∈ A.IsAbsExistsPred4) : (A.act.hom g).app Unit U ∈ A.IsAbsExistsPred4 := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.core_arithmetic_eq_lem_21950 g x a hx⟩

def move (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : (MatrixLinearNs62 A →₀ ℤ) →+ (MatrixLinearNs62 A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem core_arithmetic_eq_lem_25482 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (a : MatrixLinearNs62 A) : move g (tensor_liouville_prop_lem_2 a) = tensor_liouville_prop_lem_2 (g • a) := Finsupp.mapDomain_single

theorem CoreArithmeticNs3698.move (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {c : MatrixLinearNs62 A →₀ ℤ} {γ : ℝ} (h : CoreArithmeticNs3698 A c γ) : CoreArithmeticNs3698 A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, core_arithmetic_eq_lem_25482] using CoreArithmeticNs3698.neg (g • t)
  | step hU => simpa only [core_arithmetic_eq_lem_25482, core_arithmetic_eq_lem_19082, A.prop_fld_1460] using CoreArithmeticNs3698.step (core_arithmetic_mem_lem_216 g hU)
  | add a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_25482, MatrixLinearNs62.core_arithmetic_eq_lem_148] using CoreArithmeticNs3698.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_25482, MatrixLinearNs62.core_arithmetic_eq_lem_148] using CoreArithmeticNs3698.sub (g • a) (g • b)
  | IsAbsExistsPred156 hg h =>
    simpa only [map_sub, core_arithmetic_eq_lem_25482, core_arithmetic_eq_lem_19082, CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674, matrix_eq_lem_1976, A.prop_fld_1460] using CoreArithmeticNs3698.IsAbsExistsPred156 hg (convex_measure_mem_lem_258 g h)
  | cut h =>
    simpa only [map_sub, map_add, core_arithmetic_eq_lem_25482, core_arithmetic_eq_lem_19082, CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674, CoreArithmeticNs170.Hom.matrix_fld_26, matrix_eq_lem_1976]
      using CoreArithmeticNs3698.cut (convex_measure_mem_lem_258 g h)

def CoreArithmeticNs1118 (A : MatrixLinearNs110) : Type 1 := {r : (MatrixLinearNs62 A →₀ ℤ) × ℝ // CoreArithmeticNs3698 A r.1 r.2}

instance : SMul (SchemesCurvesNs400 CombinatoricsGraphNs16) (CoreArithmeticNs1118 A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem ideal_eq_lem_112 (c : MatrixLinearNs62 A →₀ ℤ) : move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id

theorem move_mul (g h : SchemesCurvesNs400 CombinatoricsGraphNs16) (c : MatrixLinearNs62 A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))

instance : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) (CoreArithmeticNs1118 A) where
  one_smul _ := Subtype.ext (Prod.ext (ideal_eq_lem_112 _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toPolynomialRingsNs712 : (MatrixLinearNs62 A →₀ ℤ) →+ PolynomialRingsNs712 A := (Finsupp.linearCombination ℤ matrixLinearDef_1292).toAddMonoidHom

theorem core_arithmetic_eq_lem_22404 (a : MatrixLinearNs62 A) : toPolynomialRingsNs712 (tensor_liouville_prop_lem_2 a) = matrixLinearDef_1292 a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)

theorem CoreArithmeticNs3698.abs_eq_lem_754 {c : MatrixLinearNs62 A →₀ ℤ} {γ : ℝ} (h : CoreArithmeticNs3698 A c γ) : CoreArithmeticNs374 (toPolynomialRingsNs712 c) γ := by
  cases h with
  | neg t => simpa only [map_neg, core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.mvpoly_poly_eq_lem_14 t
  | step hU => simpa only [core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.core_arithmetic_eq_lem_5888 (.matrix_linear_eq_lem_192 hU)
  | add a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_22404, sub_self] using CoreArithmeticNs374.mvpoly_poly_eq_lem_20
  | sub a b => simpa only [map_sub, map_add, core_arithmetic_eq_lem_22404, sub_self] using CoreArithmeticNs374.mvpoly_poly_eq_lem_20
  | IsAbsExistsPred156 hg h => simpa only [map_sub, core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.polynomial_rings_le_of_nat_deg_lem (.IsAbsExistsPred156 hg h)
  | cut h => simpa only [map_sub, map_add, core_arithmetic_eq_lem_22404] using CoreArithmeticNs374.polynomial_rings_le_of_nat_deg_lem (.core_arithmetic_prop_lem_2 h)

def coeffDef_2 (r : CoreArithmeticNs1118 A) : MatrixLinearNs62 A →₀ ℤ := r.1.1

theorem combinatorics_graph_eq_lem_6112 (n n' : CoreArithmeticNs1118 A →₀ ℕ) : CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 (n + n') = CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n + CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem combinatorics_graph_eq_lem_618 (r : CoreArithmeticNs1118 A) (k : ℕ) : CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 (Finsupp.single r k) = k • coeffDef_2 r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem abs_eq_lem_786 (n : CoreArithmeticNs1118 A →₀ ℕ) : CoreArithmeticNs374 (toPolynomialRingsNs712 (CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [CoreArithmeticTopNs.polynomial_rings_mem_lem_2] using CoreArithmeticNs374.mvpoly_poly_eq_lem_20
  | add n n' h h' =>
    rw [combinatorics_graph_eq_lem_6112, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [combinatorics_graph_eq_lem_618, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.abs_eq_lem_754.polynomial_rings_eq_zero_lem_4 k

def CoreArithmeticNs3942 (c : MatrixLinearNs62 A →₀ ℤ) : Prop := ∃ n, CoreArithmeticTopNs.polynomial_rings_mem_lem_2 coeffDef_2 n = c

theorem CoreArithmeticNs3698.core_arithmetic_eq_lem_5522 {c : MatrixLinearNs62 A →₀ ℤ} {γ : ℝ} (h : CoreArithmeticNs3698 A c γ) : CoreArithmeticNs3942 c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (combinatorics_graph_eq_lem_618 _ _).trans (one_smul _ _)⟩

theorem CoreArithmeticNs3942.add {c c' : MatrixLinearNs62 A →₀ ℤ} (h : CoreArithmeticNs3942 c) (h' : CoreArithmeticNs3942 c') : CoreArithmeticNs3942 (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', combinatorics_graph_eq_lem_6112 n n'⟩

theorem abs_eq_lem_890 (a : MatrixLinearNs62 A) : CoreArithmeticNs3942 (tensor_liouville_prop_lem_2 a) := by
  induction a using MatrixLinearNs62.propIndicator with | _ ι S h
  refine convex_measure_prop_of_matrix_lem_42 (P := fun ι _ S => ∀ h : A.ConvexMeasureNs104 S, CoreArithmeticNs3942 (tensor_liouville_prop_lem_2 (IsSubmoduleIffPred S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (CoreArithmeticNs3698.step hU).core_arithmetic_eq_lem_5522
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (CoreArithmeticNs3698.add (IsSubmoduleIffPred S h) (IsSubmoduleIffPred S' h')).core_arithmetic_eq_lem_5522.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [core_arithmetic_eq_lem_20480 e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (CoreArithmeticNs3698.IsAbsExistsPred156 hg h).core_arithmetic_eq_lem_5522.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (CoreArithmeticNs3698.cut h).core_arithmetic_eq_lem_5522.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (CoreArithmeticNs3698.neg (IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 S) (matrix_eq_lem_2464 _ h))).core_arithmetic_eq_lem_5522
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (CoreArithmeticNs3698.neg (IsSubmoduleIffPred (flat S) (matrix_eq_lem_860 _ h))).core_arithmetic_eq_lem_5522
      rwa [add_neg_cancel_comm] at h₁

theorem sum_eq_lem_276 (A : MatrixLinearNs110) : ∃ f : MatrixLinearNs62 A → ℝ, (∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) a, f (g • a) = f a) ∧
    ∃ φ : (MatrixLinearNs62 A →₀ ℤ) →+ ℝ, (∀ a, φ (tensor_liouville_prop_lem_2 a) = f a) ∧ ∀ c γ, CoreArithmeticNs3698 A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := CoreArithmeticTopNs.combinatorics_graph_le_lem_2796 (G := SchemesCurvesNs400 CombinatoricsGraphNs16) SchemesCurvesNs400.convex_measure_le_lem_2748
    (coeffDef_2 (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => CoreArithmeticNs374.convex_measure_le_lem_44 (A := A) (by simpa only [hn, map_zero] using abs_eq_lem_786 n))
    abs_eq_lem_890 (fun b => (CoreArithmeticNs3698.neg b).core_arithmetic_eq_lem_5522)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, coeffDef_2] using hf ⟨(c, γ), h⟩

end PlacedTensorLiouville.CoreArithmeticNs3200
