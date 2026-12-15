module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs2120

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {q q' CoreArithmeticNs3504 M : ℕ} [NeZero q] [NeZero q'] [NeZero CoreArithmeticNs3504] [NeZero M]

def zmodZmodDef_188 (X₁ : towerBound → ZMod q) (E : towerBound → ZMod CoreArithmeticNs3504) (X' : towerBound → ZMod q') : towerBound → ZMod q :=
  fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q)

def zmodZmodDef_146 (r : towerBound → ZMod CoreArithmeticNs3504) (B'' : towerBound → ZMod M) (X₁ : towerBound → ZMod q) (E : towerBound → ZMod CoreArithmeticNs3504) : towerBound → ZMod (CoreArithmeticNs3504 * M) :=
  fun o => (((r o).val + CoreArithmeticNs3504 * (B'' o).val : ℕ) : ZMod (CoreArithmeticNs3504 * M)) - ((X₁ o).val : ZMod (CoreArithmeticNs3504 * M)) -
    ((E o).val : ZMod (CoreArithmeticNs3504 * M))

def IsZmodZmodLtPred12 (r : towerBound → ZMod CoreArithmeticNs3504) (B'' : towerBound → ZMod M) (X' : towerBound → ZMod q') : towerBound → ZMod (CoreArithmeticNs3504 * M) :=
  fun o => (((r o).val + CoreArithmeticNs3504 * (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X') o).val : ℕ) : ZMod (CoreArithmeticNs3504 * M))

theorem combinatorics_graph_lt_lem_484 {a b : ℕ} (ha : a < CoreArithmeticNs3504) (hb : b < M) : a + CoreArithmeticNs3504 * b < CoreArithmeticNs3504 * M := by
  have hb' : b + 1 ≤ M := hb
  have h1 : CoreArithmeticNs3504 * (b + 1) ≤ CoreArithmeticNs3504 * M := Nat.mul_le_mul (le_refl CoreArithmeticNs3504) hb'
  rw [mul_add_one] at h1
  omega

def IsCombinatoricsGraphIffPred (t : ZMod CoreArithmeticNs3504 × ZMod M) : ZMod (CoreArithmeticNs3504 * M) := ((t.1.val + CoreArithmeticNs3504 * t.2.val : ℕ) : ZMod (CoreArithmeticNs3504 * M))

theorem inj_zmod_eq_lem_14 (t : ZMod CoreArithmeticNs3504 × ZMod M) : (IsCombinatoricsGraphIffPred t).val = t.1.val + CoreArithmeticNs3504 * t.2.val := by
  unfold IsCombinatoricsGraphIffPred
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (combinatorics_graph_lt_lem_484 (ZMod.val_lt _) (ZMod.val_lt _))

theorem inj_eq_lem_488 : Function.Injective (IsCombinatoricsGraphIffPred (CoreArithmeticNs3504 := CoreArithmeticNs3504) (M := M)) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [inj_zmod_eq_lem_14, inj_zmod_eq_lem_14] at h'
  have hm : (s.1.val + CoreArithmeticNs3504 * s.2.val) % CoreArithmeticNs3504 = (t.1.val + CoreArithmeticNs3504 * t.2.val) % CoreArithmeticNs3504 := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
  rw [hm] at h'
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne CoreArithmeticNs3504)) (Nat.add_left_cancel h')
  exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ h2)

def zmodDef_18 : ZMod CoreArithmeticNs3504 × ZMod M ≃ ZMod (CoreArithmeticNs3504 * M) :=
  Equiv.ofBijective IsCombinatoricsGraphIffPred ((Fintype.bijective_iff_injective_and_card _).2
    ⟨inj_eq_lem_488, by simp [ZMod.card]⟩)

theorem disjoint_exists_lem_62 (X₁ : towerBound → ZMod q) (E : towerBound → ZMod CoreArithmeticNs3504) (X' : towerBound → ZMod q')
    (hU : MatrixLinearNs1134 (fun o => (X₁ o, E o, X' o))) :
    ∃ (r : towerBound → ZMod CoreArithmeticNs3504) (B'' : towerBound → ZMod M), MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o)) := by
  obtain ⟨R, hR, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod CoreArithmeticNs3504 × ZMod M) hU.1
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 R (fun o => (X₁ o, E o, X' o))) := convex_measure_iff_lem_102.2 ⟨hR, hU, hi⟩
  let e : (ZMod CoreArithmeticNs3504 × ZMod M) × (ZMod q × ZMod CoreArithmeticNs3504 × ZMod q') ≃
      ZMod CoreArithmeticNs3504 × ZMod M × ZMod q' × ZMod q × ZMod CoreArithmeticNs3504 :=
    { toFun := fun t => (t.1.1, t.1.2, t.2.2.2, t.2.1, t.2.2.1)
      invFun := fun s => ((s.1, s.2.1), (s.2.2.2.1, s.2.2.2.2, s.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun o => (R o).1, fun o => (R o).2, CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2 e⟩

variable {r : towerBound → ZMod CoreArithmeticNs3504} {B'' : towerBound → ZMod M} {X₁ : towerBound → ZMod q} {E : towerBound → ZMod CoreArithmeticNs3504} {X' : towerBound → ZMod q'}

theorem convex_measure_prop_lem_1658 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 r B'') ∧ Indep (mvpoly_poly_eq_lem_28 r B'') (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) := by
  let e1 : ZMod CoreArithmeticNs3504 × ZMod M × ZMod q' × ZMod q × ZMod CoreArithmeticNs3504 ≃
      (ZMod CoreArithmeticNs3504 × ZMod M) × (ZMod q' × (ZMod q × ZMod CoreArithmeticNs3504)) :=
    { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 r B'') (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E))) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e1
  have hs := convex_measure_iff_lem_102.1 h
  exact ⟨hs.1, hs.2.2⟩

theorem convex_measure_prop_lem_1606 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 r (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X'))) ∧ Indep (mvpoly_poly_eq_lem_28 r (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X'))) (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) := by
  obtain ⟨hu, hi⟩ := convex_measure_prop_lem_1658 hU
  exact Indep.wittSubspaceDef_454 hu hi
    (fun z => (Equiv.refl (ZMod CoreArithmeticNs3504)).prodCongr (Equiv.addRight (((z.1.val : ℤ) : ZMod M))))

theorem convex_measure_prop_lem_834 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    MatrixLinearNs1134 (IsZmodZmodLtPred12 r B'' X') ∧ Indep (IsZmodZmodLtPred12 r B'' X') (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) := by
  obtain ⟨hu, hi⟩ := convex_measure_prop_lem_1606 hU
  have hf : IsConvexMeasureEqPred184 (IsZmodZmodLtPred12 r B'' X') (mvpoly_poly_eq_lem_28 r (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X'))) := by
    intro ω ω' h
    exact congrArg IsCombinatoricsGraphIffPred h
  exact ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu zmodDef_18, hi.mono hf (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)⟩

theorem convex_measure_prop_lem_1332 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    MatrixLinearNs1134 (zmodZmodDef_146 r B'' X₁ E) ∧ Indep (zmodZmodDef_146 r B'' X₁ E) (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) := by
  obtain ⟨hu, hi⟩ := convex_measure_prop_lem_1658 hU
  have hf : IsConvexMeasureEqPred184 (fun o => IsCombinatoricsGraphIffPred (r o, B'' o)) (mvpoly_poly_eq_lem_28 r B'') := fun ω ω' h => congrArg IsCombinatoricsGraphIffPred h
  have h_le_hyp_8298 : MatrixLinearNs1134 (fun o => IsCombinatoricsGraphIffPred (r o, B'' o)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu zmodDef_18
  have h_integrable_hyp_114 : Indep (fun o => IsCombinatoricsGraphIffPred (r o, B'' o)) (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) :=
    hi.mono hf (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  exact Indep.wittSubspaceDef_454 h_le_hyp_8298 h_integrable_hyp_114 (fun z => (Equiv.subRight ((z.2.1.val : ZMod (CoreArithmeticNs3504 * M)))).trans
    (Equiv.subRight ((z.2.2.val : ZMod (CoreArithmeticNs3504 * M)))))

theorem zmod_eq_lem_1096 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : MatrixLinearNs1134 X₁ ∧ Indep X₁ (mvpoly_poly_eq_lem_28 E X') := by
  let e2 : ZMod CoreArithmeticNs3504 × ZMod M × ZMod q' × ZMod q × ZMod CoreArithmeticNs3504 ≃
      (ZMod q × (ZMod CoreArithmeticNs3504 × ZMod q')) × (ZMod CoreArithmeticNs3504 × ZMod M) :=
    { toFun := fun t => ((t.2.2.2.1, (t.2.2.2.2, t.2.2.1)), (t.1, t.2.1))
      invFun := fun s => (s.2.1, s.2.2, s.1.2.2, s.1.1, s.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X₁ (mvpoly_poly_eq_lem_28 E X')) (mvpoly_poly_eq_lem_28 r B'')) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e2
  have hs := convex_measure_iff_lem_102.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h)
  exact ⟨hs.1, hs.2.2⟩

theorem zmod_eq_lem_628 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : MatrixLinearNs1134 B'' ∧ Indep B'' X' := by
  let matrix_linear_eq_lem_9940 : ZMod CoreArithmeticNs3504 × ZMod M × ZMod q' × ZMod q × ZMod CoreArithmeticNs3504 ≃
      (ZMod M × ZMod q') × (ZMod CoreArithmeticNs3504 × (ZMod q × ZMod CoreArithmeticNs3504)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 X₁ E))) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU matrix_linear_eq_lem_9940
  have hs := convex_measure_iff_lem_102.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h)
  exact ⟨hs.1, hs.2.2⟩

theorem convex_measure_eq_lem_4396 : IsConvexMeasureEqPred184 (zmodZmodDef_188 X₁ E X') (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) := by
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [zmodZmodDef_188, h1, h2, h3]

theorem convex_measure_eq_lem_7106 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : MatrixLinearNs1134 (zmodZmodDef_188 X₁ E X') := by
  obtain ⟨hu, hi⟩ := zmod_eq_lem_1096 hU
  have hm : zmodZmodDef_188 X₁ E X' =
      fun ω => X₁ ω + (((E ω).val : ZMod q) + ((CoreArithmeticNs3504 * (X' ω).val : ℕ) : ZMod q)) :=
    funext fun ω => by simp only [zmodZmodDef_188, add_assoc]
  rw [hm]
  exact (Indep.wittSubspaceDef_454 hu hi
    (fun z => Equiv.addRight (((z.1.val : ZMod q)) + ((CoreArithmeticNs3504 * z.2.val : ℕ) : ZMod q)))).1

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, mvpoly_poly_eq_lem_28 X₁ E o)) ∧
    MatrixLinearNs1134 (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X')) ∧ Indep (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X')) r ∧
    MatrixLinearNs1134 (IsZmodZmodLtPred12 r B'' X') ∧ Indep (IsZmodZmodLtPred12 r B'' X') (mvpoly_poly_eq_lem_28 X₁ E) ∧
    MatrixLinearNs1134 (zmodZmodDef_188 X₁ E X') ∧ Indep (zmodZmodDef_188 X₁ E X') (zmodZmodDef_146 r B'' X₁ E) ∧
    Indep (zmodZmodDef_146 r B'' X₁ E) (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) ∧
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₁ E))) (mvpoly_poly_eq_lem_28 (zmodZmodDef_146 r B'' X₁ E) (mvpoly_poly_eq_lem_28 X₁ E)) := by
  have hV := convex_measure_prop_lem_1606 hU
  have hVs := convex_measure_iff_lem_102.1 hV.1
  have hW := convex_measure_prop_lem_834 hU
  have hB := convex_measure_prop_lem_1332 hU
  refine ⟨hU, hVs.2.1, hVs.2.2.symm, hW.1,
    hW.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 _ _), convex_measure_eq_lem_7106 hU,
    hB.2.symm.mono convex_measure_eq_lem_4396 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _), hB.2, ?_⟩
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [zmodZmodDef_146] at h1
  rw [h2, h3] at h1
  have hd : IsCombinatoricsGraphIffPred (r ω, B'' ω) = IsCombinatoricsGraphIffPred (r ω', B'' ω') := sub_left_inj.1 (sub_left_inj.1 h1)
  have hp := inj_eq_lem_488 hd
  simp only [Prod.mk.injEq] at hp
  exact ⟨hp.1, hp.2, h2, h3⟩

theorem convex_measure_ne_lem_40 (o : towerBound) : core_arithmetic_iff_lem_206 (IsZmodZmodLtPred12 r B'' X') o = ((r o).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X')) o := by
  show ((IsCombinatoricsGraphIffPred (r o, mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X') o)).val : ℤ) =
    ((r o).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * ((mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X') o).val : ℤ)
  rw [inj_zmod_eq_lem_14]
  push_cast
  ring

theorem convex_measure_ne_lem_90 (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (IsZmodZmodLtPred12 r B'' X') o ≠ ((zmodZmodDef_146 r B'' X₁ E o).val : ℤ) + ((1 : ℕ) : ℤ) * core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') o) ≤
      2 * CoreArithmeticNs3504 * q' / q + q' / M + q / (CoreArithmeticNs3504 * M) := by
  obtain ⟨h_ne_zero_hyp_2002, hBX⟩ := zmod_eq_lem_628 hU
  obtain ⟨h_det_hyp_82, h_step_hyp_38152⟩ := zmod_eq_lem_1096 hU
  obtain ⟨h_le_hyp_8298, h_integrable_hyp_114⟩ := convex_measure_prop_lem_834 hU
  have p1 := convex_measure_ne_lem_50 (X := B'') (V := core_arithmetic_iff_lem_206 X') h_ne_zero_hyp_2002
    (hBX.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h])) (m := (q' : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (X' ω)).le
      simp only [core_arithmetic_iff_lem_206, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hsx : mvpolyPolyDef_12 X₁ (fun ω => ((E ω).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * ((X' ω).val : ℤ)) = zmodZmodDef_188 X₁ E X' := by
    funext ω
    simp only [mvpolyPolyDef_12, zmodZmodDef_188]
    push_cast
    ring
  have p2 := convex_measure_ne_lem_50 (X := X₁) (V := fun ω => ((E ω).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * ((X' ω).val : ℤ)) h_det_hyp_82
    (h_step_hyp_38152.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      simp only [h.1, h.2])) (m := (CoreArithmeticNs3504 : ℝ) * q')
    (fun ω => by
      have h := combinatorics_graph_lt_lem_484 (M := q') (ZMod.val_lt (E ω)) (ZMod.val_lt (X' ω))
      have h' : ((E ω).val : ℝ) + (CoreArithmeticNs3504 : ℝ) * (X' ω).val ≤ (CoreArithmeticNs3504 : ℝ) * q' := by exact_mod_cast h.le
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact h')
  rw [hsx] at p2
  have core_arithmetic_ne_zero_lem_70 := convex_measure_ne_lem_50 (X := IsZmodZmodLtPred12 r B'' X') (V := fun ω => -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω) h_le_hyp_8298
    (h_integrable_hyp_114.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, convex_measure_eq_lem_4396 ω ω' h]))
    (m := (q : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (zmodZmodDef_188 X₁ E X' ω)).le
      simp only [core_arithmetic_iff_lem_206, Int.cast_neg, Int.cast_natCast, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have h_le_hyp_14884 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω ≠ core_arithmetic_iff_lem_206 X₁ ω + (((E ω).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * ((X' ω).val : ℤ)) ∨
      core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (IsZmodZmodLtPred12 r B'' X') (fun ω => -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω)) ω ≠
        core_arithmetic_iff_lem_206 (IsZmodZmodLtPred12 r B'' X') ω + -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω) ≤ (CoreArithmeticNs3504 : ℝ) * q' / q + q / ((CoreArithmeticNs3504 * M : ℕ) : ℝ) :=
    (ConvexMeasureNs72.convex_measure_le_lem_1206
      (B := fun ω => core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω ≠ core_arithmetic_iff_lem_206 X₁ ω + (((E ω).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * ((X' ω).val : ℤ)))
      (C := fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (IsZmodZmodLtPred12 r B'' X') (fun ω => -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω)) ω ≠
        core_arithmetic_iff_lem_206 (IsZmodZmodLtPred12 r B'' X') ω + -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω)
      (fun ω h2 h3 hh => hh.elim h2 h3)).trans (add_le_add p2 core_arithmetic_ne_zero_lem_70)
  refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X')) ω ≠ core_arithmetic_iff_lem_206 B'' ω + core_arithmetic_iff_lem_206 X' ω)
    (C := fun ω => core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω ≠ core_arithmetic_iff_lem_206 X₁ ω + (((E ω).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * ((X' ω).val : ℤ)) ∨
      core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (IsZmodZmodLtPred12 r B'' X') (fun ω => -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω)) ω ≠
        core_arithmetic_iff_lem_206 (IsZmodZmodLtPred12 r B'' X') ω + -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω) ?_).trans ?_
  · intro ω n1 h_ne_hyp_416
    push_neg at n1 h_ne_hyp_416
    obtain ⟨polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := h_ne_hyp_416
    have hV : (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X') ω).val = (B'' ω).val + (X' ω).val := by
      have h : ((mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X') ω).val : ℤ) = ((B'' ω).val : ℤ) + ((X' ω).val : ℤ) := n1
      exact_mod_cast h
    have hX : (zmodZmodDef_188 X₁ E X' ω).val = (X₁ ω).val + ((E ω).val + CoreArithmeticNs3504 * (X' ω).val) := by
      have h : ((zmodZmodDef_188 X₁ E X' ω).val : ℤ) =
          ((X₁ ω).val : ℤ) + (((E ω).val : ℤ) + (CoreArithmeticNs3504 : ℤ) * ((X' ω).val : ℤ)) := polynomial_rings_not_lem_24
      exact_mod_cast h
    have key : mvpolyPolyDef_12 (IsZmodZmodLtPred12 r B'' X') (fun ω => -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω) ω = zmodZmodDef_146 r B'' X₁ E ω := by
      show (((r ω).val + CoreArithmeticNs3504 * (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X') ω).val : ℕ) : ZMod (CoreArithmeticNs3504 * M)) +
          ((-(((zmodZmodDef_188 X₁ E X' ω).val : ℕ) : ℤ) : ℤ) : ZMod (CoreArithmeticNs3504 * M)) = zmodZmodDef_146 r B'' X₁ E ω
      rw [hV, hX]
      simp only [zmodZmodDef_146]
      push_cast
      ring
    have h3 : ((zmodZmodDef_146 r B'' X₁ E ω).val : ℤ) = core_arithmetic_iff_lem_206 (IsZmodZmodLtPred12 r B'' X') ω + -core_arithmetic_iff_lem_206 (zmodZmodDef_188 X₁ E X') ω := by
      rw [← key]
      exact convexMeasureDef_106
    intro coeff_ne_zero_of_val_lem
    apply coeff_ne_zero_of_val_lem
    rw [h3]
    push_cast
    ring
  · refine (add_le_add p1 h_le_hyp_14884).trans ?_
    have hnn : 0 ≤ (CoreArithmeticNs3504 : ℝ) * q' / q := by positivity
    have e2 : 2 * (CoreArithmeticNs3504 : ℝ) * q' / q = (CoreArithmeticNs3504 : ℝ) * q' / q + (CoreArithmeticNs3504 : ℝ) * q' / q := by ring
    push_cast
    linarith [e2]

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs2120
