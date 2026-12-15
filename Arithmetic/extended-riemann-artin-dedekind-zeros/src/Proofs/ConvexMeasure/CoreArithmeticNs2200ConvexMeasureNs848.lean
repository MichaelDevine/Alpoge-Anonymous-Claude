module

public import Proofs.CoreArithmetic.CoreArithmeticNs2200Box
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

open Classical

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

def ConvexMeasureNs848 (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U zc : ℝ) : Prop :=
  ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 m k₀ k₁ →
    (∀ (Q : ℕ) [NeZero Q], lo ≤ Real.log Q → Real.log Q ≤ U → Nonempty (w.ConvexMeasureNs1206 sc Q (P.convex_measure_eq_lem_2594 h η))) ∧
      ∀ (q : ℕ) [NeZero q], zc ≤ Real.log q → Real.log q ≤ U →
        ∃ ζ : ZmodLogZmodStruct w sc q (P.convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure AbelianHeightsNs16 (sc : CoreArithmeticNs3364) (h η : ℝ) (P : σ → AbelianHeightsNs136) (q : σ → ℕ) [∀ α, NeZero (q α)] (D R o ε : ℝ) where
  ζ : ∀ α, ZmodLogZmodStruct w sc (q α) ((P α).convex_measure_eq_lem_2594 h η)
  good : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)
  y : ConvexMeasureNs1988 w (Box q)
  rat : WittSubspaceNs42 y R D o
  sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card σ))

variable {w}

def CoreArithmeticModelNs2 (sc : CoreArithmeticNs3364) (h η : ℝ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : ConvexMeasureNs1988 w (Box q)) (P₁ : σ → AbelianHeightsNs136)
    (q₁ : σ → ℕ) [∀ α, NeZero (q₁ α)] (δ₁ : ℝ) : Prop :=
  ∀ J : ∀ α, w.ConvexMeasureNs1206 sc (q₁ α) ((P₁ α).convex_measure_eq_lem_2594 h η),
    Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))

namespace CombinatoricsGraphPairNs

variable {Pl h_step_hyp_49496 : Type} [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ}

def combinatoricsGraphDef_2 (v : ℤ) (X : Box q) (π : Pl) : ℤ :=
  (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ)

def convexMeasureDef_556 (v : ℤ) (X : Box q) : Pl → Fin 2 := fun π => if e.combinatoricsGraphDef_2 v X π = 0 then 0 else 1

def matrix_linear_prop_lem_860 (a : ℕ) (q : σ → ℕ) : σ → ℕ := fun α =>
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then a * q α else q α / a
  | Sum.inr _ => q α

def MatrixLinearNs364 (a : ℕ) (q : σ → ℕ) : Prop := 1 ≤ a ∧ ∀ π, a ∣ q (e.lo π)

def convexMeasureDef_160 (a : ℕ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) : ℕ :=
  a * (X' (e.lo π)).val + (X' (e.up π)).val % a

def convexMeasureDef_702 (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) : ℤ :=
  (((X' (e.up π)).val / a : ℕ) : ℤ) - ((X' (e.lo π)).val : ℤ) - w * (e.convexMeasureDef_160 a X' π : ℤ)

def ex (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then ((e.convexMeasureDef_702 a w X' π : ℤ) : ZMod (q α)) else ((e.convexMeasureDef_160 a X' π : ℕ) : ZMod (q α))
  | Sum.inr _ => ((X' α).val : ZMod (q α))

theorem card_eq_lem_172 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) :
    Fintype.card (Box (e.matrix_linear_prop_lem_860 a q)) = Fintype.card (Box q) := by
  haveI : Fintype h_step_hyp_49496 := Fintype.ofInjective (fun j => e (Sum.inr j)) fun j j' h => Sum.inr_injective (e.injective h)
  simp only [Box, Fintype.card_pi, ZMod.card]
  rw [← e.prod_comp (fun α => e.matrix_linear_prop_lem_860 a q α), ← e.prod_comp (fun α => q α), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [matrix_linear_prop_lem_860, Equiv.symm_apply_apply, Fin.prod_univ_two]
  congr 1
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : a ∣ q (e (Sum.inl (π, 1))) := ha.2 π
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  rw [mul_comm a, mul_assoc, Nat.mul_div_cancel' hd]

theorem inj_prop_lem_168 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q)
    (w : ℤ) : Function.Injective (e.ex (q := q) a w) := by
  intro X Y hXY
  have ha0 : 0 < a := ha.1
  have h_le_hyp_1534 : ∀ π, e.matrix_linear_prop_lem_860 a q (e.lo π) = q (e.lo π) / a := fun π => by
    simp [matrix_linear_prop_lem_860, lo, Equiv.symm_apply_apply]
  have h_le_hyp_10274 : ∀ π, e.matrix_linear_prop_lem_860 a q (e.up π) = a * q (e.up π) := fun π => by
    simp [matrix_linear_prop_lem_860, up, Equiv.symm_apply_apply]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (Z : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl), e.convexMeasureDef_160 a Z π < q (e.lo π) := fun Z π => by
    have h1 : (Z (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (h_le_hyp_1534 π)
    have h2 : (Z (e.up π)).val % a < a := Nat.mod_lt _ ha0
    have h3 : a * ((Z (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a h1
    have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    simp only [convexMeasureDef_160]
    nlinarith
  have hL : ∀ π, e.convexMeasureDef_160 a X π = e.convexMeasureDef_160 a Y π := fun π => by
    have h := congrFun hXY (e.lo π)
    have hs : e.symm (e.lo π) = Sum.inl (π, 1) := e.symm_apply_apply _
    simp only [ex, hs, show (1 : Fin 2) ≠ 0 from by decide, if_false] at h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (polynomial_rings_le_of_mvpoly_poly_lem_152 X π), ZMod.val_cast_of_lt (polynomial_rings_le_of_mvpoly_poly_lem_152 Y π)] at h'
  have h_lt_hyp_576 : ∀ π, (X (e.lo π)).val = (Y (e.lo π)).val ∧ (X (e.up π)).val % a = (Y (e.up π)).val % a :=
    fun π => by
      have h := hL π
      simp only [convexMeasureDef_160] at h
      have hx : (X (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hy : (Y (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have e1 : (a * (X (e.lo π)).val + (X (e.up π)).val % a) / a = (X (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hx, add_zero]
      have e2 : (a * (Y (e.lo π)).val + (Y (e.up π)).val % a) / a = (Y (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hy, add_zero]
      have matrix_linear_eq_lem_9940 : (X (e.lo π)).val = (Y (e.lo π)).val := by rw [← e1, ← e2, h]
      refine ⟨matrix_linear_eq_lem_9940, ?_⟩
      rw [matrix_linear_eq_lem_9940] at h
      omega
  have hU : ∀ π, (X (e.up π)).val = (Y (e.up π)).val := fun π => by
    have h := congrFun hXY (e.up π)
    have hs : e.symm (e.up π) = Sum.inl (π, 0) := e.symm_apply_apply _
    simp only [ex, hs, if_true] at h
    have h_log_height_eq_hyp_10 := hL π
    obtain ⟨hlo, absDef_164⟩ := h_lt_hyp_576 π
    simp only [convexMeasureDef_702, h_log_height_eq_hyp_10, hlo, Int.cast_sub] at h
    have h2 : (((X (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) = (((Y (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) := by
      have h3 := sub_left_injective (sub_left_injective h)
      exact_mod_cast h3
    have h_lt_hyp_860 : (X (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_le_hyp_10274 π))
    have h_lt_hyp_960 : (Y (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_le_hyp_10274 π))
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt h_lt_hyp_860, ZMod.val_cast_of_lt h_lt_hyp_960] at h4
    rw [← Nat.div_add_mod (X (e.up π)).val a, ← Nat.div_add_mod (Y (e.up π)).val a, h4, absDef_164]
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact ZMod.val_injective _ (hU π)
    · exact ZMod.val_injective _ (h_lt_hyp_576 π).1
  · have h := congrFun hXY (e (Sum.inr j))
    simp only [ex, Equiv.symm_apply_apply] at h
    have hq : e.matrix_linear_prop_lem_860 a q (e (Sum.inr j)) = q (e (Sum.inr j)) := by simp [matrix_linear_prop_lem_860, Equiv.symm_apply_apply]
    have hx : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have hy : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have h4 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at h4
    exact ZMod.val_injective _ h4

theorem convex_measure_prop_lem_310 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (w : ℤ) :
    CoreArithmeticNs118 (e.ex (q := q) a w) := by
  have hb : Function.Bijective (e.ex (q := q) a w) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.inj_prop_lem_168 ha w, e.card_eq_lem_172 ha⟩
  exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.ofBijective _ hb)

def convexMeasureDef_838 (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) : ℤ :=
  ((a : ℤ) * (((e.ex a w X' (e.up π)).val : ℤ) + w * ((e.ex a w X' (e.lo π)).val : ℤ)) +
      ((e.ex a w X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ)) / ((a : ℤ) * q (e.up π))

def convexMeasureDef_816 (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) : Pl → Fin 3 := fun π =>
  if e.convexMeasureDef_838 a w X' π = 0 then 0 else if e.convexMeasureDef_838 a w X' π = 1 then 1 else 2

def convexMeasureDef_64 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.IsCoreArithmeticExistsPred238 α then 0 else X α

def polynomialRingsDef_204 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.IsCoreArithmeticExistsPred238 α then X α else 0

def IsLogNeZeroPred [∀ α, NeZero (q α)] (v : ℤ) (y : ConvexMeasureNs1988 w (Box q)) : ConvexMeasureNs1988 w (Box q) :=
  convex_measure_prop_lem_130 1 (e.convexMeasureDef_556 v) (tensorLiouvilleDef_10 (e.wittSubspaceDef_454 v) (e.core_arithmetic_prop_lem_1088 v) y)

def injDef_16 [∀ α, NeZero (q α)] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) (t : ℝ≥0)
    (R : ℕ) {a : ℕ} (ha : e.MatrixLinearNs364 a q) [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (y : ConvexMeasureNs1988 w (Box q)) :
    ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a q)) :=
  ideal_exists_lem 1 e.convexMeasureDef_64 e.polynomialRingsDef_204
    (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi)
      (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi)
        (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.IsLogNeZeroPred (ν v) y)))

def val_exists_lem (h η lam : ℝ) (k : ℤ) : ℝ≥0 := Real.toNNReal (h * Real.exp ((k + 1) * η) / lam)

def IsAbsEqZeroPred8 (P : σ → AbelianHeightsNs136) (f : σ → ℤ → ℕ) (φ : ℤ → ℝ≥0) : σ → AbelianHeightsNs136 := fun α j k =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        (if i = 0 then P α j k - φ k else P α j k + φ k)
      else P α j k
  | Sum.inr _ => P α j k

end CombinatoricsGraphPairNs

end ArtinDedekindLSeries.CoreArithmeticNs2200
