module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618DisjointExists16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodNe82
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace CombinatoricsGraphNs788

theorem sum_zmod_eq_lem_38 {m q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : convexMeasureDef_696 D q) :
    ρ (core_arithmetic_iff_lem_206 b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold core_arithmetic_iff_lem_206
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem artin_galois_eq_lem_6138 {q : ℕ} (b : Module.Basis D ℤ O) (x : convexMeasureDef_696 D q) (j : D) :
    b.repr (core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  unfold core_arithmetic_iff_lem_206
  rw [Module.Basis.repr_sum_self]

theorem zmod_eq_lem_722 {q q' : ℕ} (b : Module.Basis D ℤ O) (x : convexMeasureDef_696 D q) (y : convexMeasureDef_696 D q') (v : ℕ) (j : D) :
    coreArithmeticDef_818 b x (-(v : ℤ) • core_arithmetic_iff_lem_206 b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • core_arithmetic_iff_lem_206 b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, artin_galois_eq_lem_6138]

theorem combinatorics_graph_eq_lem_1716 {Γ : Type} (g : convexMeasureDef_312) {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (P : Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (convex_measure_eq_lem_1760 g Z ω)) = card_abs_prod_le_lem (fun ω => P (Z ω)) :=
  convex_measure_eq_lem_3330 g (IsConvexMeasureExistsPred82.comp P)

theorem sum_zmod_eq_lem_18 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def zmodZmodDef_70 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk]

theorem surj_prop_of_zmod_lem_4 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (zmodZmodDef_70 b ρ) := by
  intro a
  refine ⟨fun j => (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, sum_zmod_eq_lem_18, mul_one]
  exact Prod.ext (key a.1) (key a.2)

end CombinatoricsGraphNs788

open CombinatoricsGraphNs788

theorem zmod_prop_lem_62 (b : Module.Basis D ℤ O) [Nonempty D] {q matrix_det_ne_zero_of_lin_indep_lem_4 k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ matrix_det_ne_zero_of_lin_indep_lem_4) (hbq : matrix_det_ne_zero_of_lin_indep_lem_4 ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * matrix_det_ne_zero_of_lin_indep_lem_4) (hq' : q' = q / Nat.sqrt q)
    {L : towerBound → convexMeasureDef_696 D q} (hL : MatrixLinearNs1134 L) :
    ∃ (X : towerBound → convexMeasureDef_696 D q₀) (Y : towerBound → convexMeasureDef_696 D q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ matrix_det_ne_zero_of_lin_indep_lem_4 → ∀ ρ : O →+* ZMod m, ∃ E E₀ : towerBound → ZMod m,
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀) ∧ Indep E₀ (mvpoly_poly_eq_lem_28 L E) ∧
        card_abs_prod_le_lem (fun ω => E ω ≠ ρ (core_arithmetic_iff_lem_206 b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        card_abs_prod_le_lem (fun ω => E₀ ω ≠ ρ (core_arithmetic_iff_lem_206 b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / matrix_det_ne_zero_of_lin_indep_lem_4 ∧
        ∀ v : ℕ, v ≤ k → card_abs_prod_le_lem (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (-(v : ℤ) • core_arithmetic_iff_lem_206 b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / matrix_det_ne_zero_of_lin_indep_lem_4 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have h_step_hyp_10218 := (convex_measure_iff_lem_316 (E := fun j ω => L ω j)).1 hL
  obtain ⟨ℓ, h_step_hyp_52982⟩ : ∃ ℓ : towerBound → ZMod q, ℓ = fun ω => L ω j₀ := ⟨_, rfl⟩
  have hℓ : MatrixLinearNs1134 ℓ := h_step_hyp_52982 ▸ h_step_hyp_10218.1 j₀
  obtain ⟨X₁, Y₁, h_step_hyp_13808, hE⟩ := zmod_ne_lem_82 (k := k) hb hbq hq₀ hq' hℓ
  have h_exp_le_hyp_114 := fun i : Fin matrix_det_ne_zero_of_lin_indep_lem_4 => hE (i.val + 1) i.isLt
  choose E E₀ h_lt_hyp_2190 using h_exp_le_hyp_114
  have hX₁ : Loc X₁ := (convex_measure_iff_lem_102.1 h_step_hyp_13808).1.1
  have h_eq_hyp_166 : Loc Y₁ := (convex_measure_iff_lem_102.1 h_step_hyp_13808).2.1.1
  have h_step_hyp_4898 : ∀ i, Loc (E i) := fun i => (convex_measure_iff_lem_102.1 (h_lt_hyp_2190 i).1).1.1
  have h_step_hyp_37886 : ∀ i, Loc (E₀ i) := fun i => (convex_measure_iff_lem_102.1 (h_lt_hyp_2190 i).1).2.1.1
  have h_step_hyp_50406 : Loc (mvpoly_poly_eq_lem_28 X₁ (mvpoly_poly_eq_lem_28 Y₁ (fun ω i => mvpoly_poly_eq_lem_28 (E i) (E₀ i) ω))) :=
    hX₁.mvpoly_poly_eq_lem_28 (h_eq_hyp_166.mvpoly_poly_eq_lem_28 (Loc.coreArithmeticDef_34 fun i => (h_lt_hyp_2190 i).1.1))
  obtain ⟨g, h_mem_hyp_4372, constantH, -⟩ := core_arithmetic_eq_lem_5472 (L := fun j ω => L ω j) hL (Z := fun _ : towerBound => ())
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 hL.1) hℓ h_step_hyp_50406
  have h_le_hyp_2188 : CombinatoricsGraphNs454 fun j => convex_measure_eq_lem_1760 (g j) (mvpoly_poly_eq_lem_28 X₁ (mvpoly_poly_eq_lem_28 Y₁ (fun ω i => mvpoly_poly_eq_lem_28 (E i) (E₀ i) ω))) :=
    core_arithmetic_eq_lem_23552 constantH (fun _ => Prod.snd)
  refine ⟨fun ω j => convex_measure_eq_lem_1760 (g j) X₁ ω, fun ω j => convex_measure_eq_lem_1760 (g j) Y₁ ω, ?_, ?_⟩
  · have hT : MatrixLinearNs1134 fun ω j => mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g j) X₁) (convex_measure_eq_lem_1760 (g j) Y₁) ω :=
      convex_measure_iff_lem_316.2 ⟨fun j => h_step_hyp_13808.convex_measure_eq_lem_1760 (g j), core_arithmetic_eq_lem_23552 h_le_hyp_2188 (fun _ w => (w.1, w.2.1))⟩
    let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hT e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := h_lt_hyp_2190 ⟨i, hm⟩
  have h_step_hyp_56518 : CombinatoricsGraphNs454 fun j => mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩)) (convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩)) :=
    core_arithmetic_eq_lem_23552 h_le_hyp_2188 (fun _ w => w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω => ∑ j, ρ (b j) * convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩) ω,
    fun ω => ∑ j, ρ (b j) * convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : MatrixLinearNs1134 fun ω j => mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩)) (convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩)) ω :=
      convex_measure_iff_lem_316.2 ⟨fun j => hU.convex_measure_eq_lem_1760 (g j), h_step_hyp_56518⟩
    exact hP.comp (convex_measure_prop_of_surj_lem_8 (zmodZmodDef_70 b ρ) (surj_prop_of_zmod_lem_4 b ρ))
  · have h_step_hyp_16554 : ∀ j, Indep (convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩)) (mvpoly_poly_eq_lem_28 (fun ω => L ω j) (convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩))) := by
      intro j
      have hj : Indep (convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩)) (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g j) ℓ) (convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩))) := by
        refine (hI.convex_measure_eq_lem_1760 (g j)).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [h_mem_hyp_4372 j] at hj
    have hAB : CombinatoricsGraphNs454 fun j => mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩)) (mvpoly_poly_eq_lem_28 (fun ω => L ω j) (convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩))) :=
      core_arithmetic_eq_lem_23552 constantH (fun _ p => ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (core_arithmetic_eq_lem_6616 hAB h_step_hyp_16554).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t : D → ZMod (i + 1) => ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (congrArg (fun t : D → ZMod q × ZMod (i + 1) => ∑ j, ρ (b j) * (t j).2) h)
  · calc card_abs_prod_le_lem (fun ω => ∑ j, ρ (b j) * convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩) ω ≠ ρ (core_arithmetic_iff_lem_206 b (L ω)))
        ≤ card_abs_prod_le_lem (fun ω => ∃ j ∈ Finset.univ, convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩) ω ≠
            (((convex_measure_eq_lem_1760 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [sum_zmod_eq_lem_38]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j), congrFun (h_mem_hyp_4372 j) ω]
      _ ≤ ∑ j, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩) ω ≠ (((convex_measure_eq_lem_1760 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          sum_exists_lem_126 _ _
      _ = ∑ _j : D, card_abs_prod_le_lem (fun ω => E ⟨i, hm⟩ ω ≠ matrixLinearDef_666 (i + 1) (MatrixLinearNs370.core_arithmetic_iff_lem_206 ℓ) ω) :=
          Finset.sum_congr rfl fun j _ => combinatorics_graph_eq_lem_1716 (g j) ((h_step_hyp_4898 ⟨i, hm⟩).mvpoly_poly_eq_lem_28 hℓ.1)
            (fun p : ZMod (i + 1) × ZMod q => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := Finset.sum_le_sum fun _ _ => h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · calc card_abs_prod_le_lem (fun ω => ∑ j, ρ (b j) * convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (core_arithmetic_iff_lem_206 b (fun j => convex_measure_eq_lem_1760 (g j) Y₁ ω)))
        ≤ card_abs_prod_le_lem (fun ω => ∃ j ∈ Finset.univ, convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((convex_measure_eq_lem_1760 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [sum_zmod_eq_lem_38]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j)]
      _ ≤ ∑ j, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩) ω ≠ (((convex_measure_eq_lem_1760 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          sum_exists_lem_126 _ _
      _ = ∑ _j : D, card_abs_prod_le_lem (fun ω => E₀ ⟨i, hm⟩ ω ≠ matrixLinearDef_666 (i + 1) (MatrixLinearNs370.core_arithmetic_iff_lem_206 Y₁) ω) :=
          Finset.sum_congr rfl fun j _ => combinatorics_graph_eq_lem_1716 (g j) ((h_step_hyp_37886 ⟨i, hm⟩).mvpoly_poly_eq_lem_28 h_eq_hyp_166)
            (fun p : ZMod (i + 1) × ZMod q' => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / matrix_det_ne_zero_of_lin_indep_lem_4 := Finset.sum_le_sum fun _ _ => h2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro v core_arithmetic_eq_lem_15176
    calc card_abs_prod_le_lem (fun ω => ∑ j, ρ (b j) * convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (fun j => convex_measure_eq_lem_1760 (g j) X₁ ω) (-(v : ℤ) • core_arithmetic_iff_lem_206 b (fun j => convex_measure_eq_lem_1760 (g j) Y₁ ω)))))
        ≤ card_abs_prod_le_lem (fun ω => ∃ j ∈ Finset.univ, convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((convex_measure_eq_lem_1760 (g j) X₁ ω + ((-(v : ℤ) * ((convex_measure_eq_lem_1760 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [sum_zmod_eq_lem_38]
          simp only [zmod_eq_lem_722]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination ρ (b j) * hc j (Finset.mem_univ j)
      _ ≤ ∑ j, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * convex_measure_eq_lem_1760 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((convex_measure_eq_lem_1760 (g j) X₁ ω + ((-(v : ℤ) * ((convex_measure_eq_lem_1760 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          sum_exists_lem_126 _ _
      _ = ∑ _j : D, card_abs_prod_le_lem (fun ω => E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            matrixLinearDef_666 (i + 1) (MatrixLinearNs370.core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X₁ fun ω' => -(v : ℤ) * MatrixLinearNs370.core_arithmetic_iff_lem_206 Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ => combinatorics_graph_eq_lem_1716 (g j) ((h_step_hyp_4898 ⟨i, hm⟩).mvpoly_poly_eq_lem_28 ((h_step_hyp_37886 ⟨i, hm⟩).mvpoly_poly_eq_lem_28 (hX₁.mvpoly_poly_eq_lem_28 h_eq_hyp_166)))
            (fun p : ZMod (i + 1) × ZMod (i + 1) × ZMod q₀ × ZMod q' => p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / matrix_det_ne_zero_of_lin_indep_lem_4 := Finset.sum_le_sum fun _ _ => h3 v core_arithmetic_eq_lem_15176
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end AnalyticZeroFree.Field
