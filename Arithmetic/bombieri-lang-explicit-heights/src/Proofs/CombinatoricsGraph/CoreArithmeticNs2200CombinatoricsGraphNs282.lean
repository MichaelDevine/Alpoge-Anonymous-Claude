module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExists
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
open CoreArithmeticNs3666 CoreArithmeticNs3634
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

def CombinatoricsGraphNs282 (x y : ConvexMeasureNs1340 W n) : Prop :=
  ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem convex_measure_eq_lem_7176 {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) := by
  obtain ⟨u₁, tensorLiouvilleDef_56, ind⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨v, matrix_linear_ne_zero_lem_490⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact convex_measure_iff_lem_102.2 ⟨v, tensorLiouvilleDef_56, matrix_linear_ne_zero_lem_490⟩

variable {x y z : ConvexMeasureNs1340 W n}
theorem CombinatoricsGraphNs282.smul (h : CombinatoricsGraphNs282 x y) (c : ℝ≥0) : CombinatoricsGraphNs282 (ConvexMeasureNs1340.mul c x) (ConvexMeasureNs1340.mul c y) := fun L L' hL => by
  rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, h L L' hL]

theorem CombinatoricsGraphNs282.combinatorics_graph_eq_of_zmod_lem_118 (h : CombinatoricsGraphNs282 x y) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ y E₂ = x (mvpolyPolyDef_42 E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (mvpolyPolyDef_42 E₁ E₂ (t + p)) ⊞₂ y E₂ = x (mvpolyPolyDef_42 E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (convex_measure_eq_lem_7176 hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [mvpolyPolyDef_42]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev coreArithmeticDef_22 (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem CombinatoricsGraphNs282.core_arithmetic_eq_of_zmod_lem_110 (h : CombinatoricsGraphNs282 x y) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) :
    convexMeasureDef_462 x y E₁ E₂ (coreArithmeticDef_22 p s) = x (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ y E₂ := by
  have line : absZmodDef_14 E₁ E₂ (coreArithmeticDef_22 p s) = mvpolyPolyDef_42 E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [mvpolyPolyDef_42, absZmodDef_14, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.combinatorics_graph_eq_of_zmod_lem_118 hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem CombinatoricsGraphNs282.trans [W.IsDense] (h : CombinatoricsGraphNs282 x y) (hx : Eqv x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z) (h' : Le y z) :
    CombinatoricsGraphNs282 x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 hL
  have abelianHeightsDef_16 := fun A : towerBound → ZMod (p ^ n) => (hz.polynomial_rings_exists_lem u').mono (inj_eq_lem_156 A L')
  have h_step_hyp_50032 : ∀ {A D}, WittSubspaceNs64 A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.coreArithmeticDef_824 D t.val_fld_6418
    have polynomial_rings_eq_lem_7266 := hy.eqv.polynomial_rings_exists_lem t.val_fld_6418
    rw [(convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 ((hx.polynomial_rings_exists_lem t.val_fld_2576).mono (convex_measure_eq_lem_7102 A L')) (abelianHeightsDef_16 A)).2,
      (convex_measure_eq_lem_3186 t'.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 ((hx.polynomial_rings_exists_lem t'.val_fld_2576).mono (convex_measure_eq_lem_7102 _ L')) (abelianHeightsDef_16 _)).2, convex_measure_eq_lem_5090 (y D),
      convex_measure_eq_lem_5090 (y D), h A D t.deriv_norm_eventually_lem]
  have move₂ : ∀ {A D}, WittSubspaceNs64 A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.polynomial_rings_exists_lem t.val_fld_2576).mono (convex_measure_eq_lem_7102 A L')
    rw [convex_measure_eq_lem_5090 (x A), (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D t.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem t.val_fld_6418) (abelianHeightsDef_16 A) fx).2,
      (convex_measure_eq_lem_3186 t'.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 _ t'.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem t'.val_fld_6418) (abelianHeightsDef_16 A) fx).2,
      h' D L' (convex_measure_iff_lem_102.2 ⟨t.val_fld_6418, u', t.matrix_linear_eq_zero_of_sum_prod_lem⟩)]
  obtain ⟨D, t⟩ := mvpoly_poly_eq_zero_lem_158 u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← h_step_hyp_50032 t₁, ← move₂ (t₁.left fun c => p * c.1), sum, h_step_hyp_50032 (t.right fun c => c), move₂ t]
  have f₁ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 L L') (x fun ω => L ω + p * L' ω) :=
    (hx.polynomial_rings_exists_lem t₁.val_fld_2576).mono (convex_measure_exists_lem_434 (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (mvpoly_poly_eq_lem_28 L L'))
  rw [← dist_eq_zero, ← (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D t.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem t.val_fld_6418)
    ((closed_abs_eq_lem_2 _).1.box _ f₁ _ (abelianHeightsDef_16 L)) ((closed_abs_eq_lem_2 _).1.box _ ((hx.polynomial_rings_exists_lem u).mono (convex_measure_eq_lem_7102 L L')) _ (abelianHeightsDef_16 L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def convexMeasureDef_14 (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => coreArithmeticDef_22 p (c i)

theorem inj_eq_lem_146 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => coreArithmeticDef_22 p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem card_zmod_eq_lem_24 (hc : Function.Injective fun i => (c i : ZMod p)) : (convexMeasureDef_14 p c).card = k := by
  classical
  rw [convexMeasureDef_14, Finset.card_image_of_injective _ (inj_eq_lem_146 hc), Finset.card_univ, Fintype.card_fin]

theorem zmod_eq_lem_690 (s : ℤ) : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (coreArithmeticDef_22 p s) = ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (AlgClosureLoc6 p)) s)

theorem combinatorics_graph_eq_of_zmod_lem_4 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (coreArithmeticDef_22 p (c i)) = z i) (s : ℤ) : IsConvexMeasureExistsPred82 p c z s = zmodDef_6 p (convexMeasureDef_14 p c) w (coreArithmeticDef_22 p s) := by
  classical
  have image : (convexMeasureDef_14 p c).map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) =
      Finset.univ.image fun i => ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    ext v
    simp [convexMeasureDef_14, zmod_eq_lem_690]
  rw [IsConvexMeasureExistsPred82, zmodDef_6, zmod_eq_lem_690]
  refine (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_).trans (congrArg (convexMeasureDef_844 p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = v := by simpa using core_arithmetic_eq_lem_15176
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← zmod_eq_lem_690, Function.leftInverse_invFun (linear_recurrence_le_lem p).injective]

theorem inj_zmod_lt_lem (hp : 7 ≤ p) : Function.Injective fun v => (((convexMeasureDef_106 v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, convexMeasureDef_106 v < p := fun v => by fin_cases v <;> simp [convexMeasureDef_106] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [convexMeasureDef_106]

theorem combinatorics_graph_eq_lem_990 : convexMeasureDef_14 p (fun v => (convexMeasureDef_106 v : ℤ)) = zmodDef_28 p := by
  ext v
  simp [convexMeasureDef_14, zmodDef_28, convexMeasureDef_106, Fin.exists_fin_succ, coreArithmeticDef_22]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
