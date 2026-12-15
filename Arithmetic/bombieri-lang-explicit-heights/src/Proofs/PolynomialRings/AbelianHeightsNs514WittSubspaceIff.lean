import Proofs.PolynomialRings.AbelianHeightsNs514LawsPolynomialRings1352

noncomputable section

namespace Arithmetic2.SearchHeights.AbelianHeightsNs514

open MvPolynomial V.SchemeSetting

abbrev IsWittSubspaceIffPred : Type := (ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ

def trunc (N : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := if i < N + 1 then x i else 0

def ComplexAnalyticNs64 (a : IsWittSubspaceIffPred) (x : ℕ → ℂ) : Prop :=
  (a.1.2.1.val fun _ => x 0) = 0 ∧ (∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0) ∧
    (∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0) ∧ x (a.2 + 1) = 1

theorem computable_lt_lem_4 (hDL : ComputableStruct8) (h_mem_hyp_3310 : ComputableComputableStruct) : LinearRecurrenceNs10 ComplexAnalyticNs64 := by
  have hb : ComputablePred fun p : (IsWittSubspaceIffPred × SearchProcedure) × ℕ => p.2 < p.1.1.1.1 + 1 :=
    computable_lt_lem_6 Computable.snd
      (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have matrix_linear_mem_lem_1702 : LinearRecurrenceNs8 fun (p : (IsWittSubspaceIffPred × SearchProcedure) × ℕ) x => trunc p.1.1.1.1 x p.2 :=
    core_arithmetic_eq_lem_2612 (h_mem_hyp_3310.ite hb (h_mem_hyp_3310.var Computable.snd) (h_mem_hyp_3310.int (f := fun _ => (0 : ℤ)) (Computable.const 0)))
      fun p x => by simp [trunc]
  have core_arithmetic_eq_lem_15176 : LinearRecurrenceNs8 fun (q : IsWittSubspaceIffPred × SearchProcedure) x => q.2.val (trunc q.1.1.1 x) :=
    core_arithmetic_eq_lem_2612 (h_mem_hyp_3310.val (c := Prod.snd) Computable.snd matrix_linear_mem_lem_1702) fun q x => rfl
  have h0 := h_mem_hyp_3310.eq core_arithmetic_eq_lem_15176 (h_mem_hyp_3310.int (f := fun _ => (0 : ℤ)) (Computable.const 0))
  have hG : LinearRecurrenceNs10 fun (a : IsWittSubspaceIffPred) x => ∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0 :=
    polynomial_rings_prop_lem_1352 (hDL.all h0.1 (l := fun a : IsWittSubspaceIffPred => a.1.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hH : LinearRecurrenceNs10 fun (a : IsWittSubspaceIffPred) x => ∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0 :=
    polynomial_rings_prop_lem_1352 (hDL.any h0.2 (l := fun a : IsWittSubspaceIffPred => a.1.2.2.2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hw : LinearRecurrenceNs10 fun (a : IsWittSubspaceIffPred) x => (a.1.2.1.val fun _ => x 0) = 0 :=
    polynomial_rings_prop_lem_1352 (h_mem_hyp_3310.eq (h_mem_hyp_3310.val (c := fun a : IsWittSubspaceIffPred => a.1.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (h_mem_hyp_3310.var (f := fun _ : IsWittSubspaceIffPred × ℕ => 0) (Computable.const 0)))
      (h_mem_hyp_3310.int (f := fun _ : IsWittSubspaceIffPred => (0 : ℤ)) (Computable.const 0))).1 fun a x => by simp
  have h1 : LinearRecurrenceNs10 fun (a : IsWittSubspaceIffPred) x => x (a.2 + 1) = 1 :=
    polynomial_rings_prop_lem_1352 (h_mem_hyp_3310.eq (h_mem_hyp_3310.var (f := fun a : IsWittSubspaceIffPred => a.2 + 1) (Computable.succ.comp Computable.snd))
      (h_mem_hyp_3310.int (f := fun _ : IsWittSubspaceIffPred => (1 : ℤ)) (Computable.const 1))).1 fun a x => by simp
  exact polynomial_rings_prop_lem_1352 (hDL.and hw (hDL.and hG (hDL.and hH h1))) fun a x => Iff.rfl

variable {N : ℕ} {w : SearchProcedure} {G H : List SearchProcedure} {θ : ℂ}

theorem mvpoly_poly_abs_lt_lem_4 {x : ℕ → ℂ} : trunc N x = IsConvexMeasureExistsPred2 (x 0) (fun j : Fin N => x (j + 1)) := by
  funext i
  cases i with
  | zero => simp [trunc]
  | succ j =>
    rw [polynomial_rings_lt_lem_58, trunc]
    by_cases h : j < N
    · simp [h]
    · simp [h]

def witt_subspace_eq_of_mvpoly_poly_lem (θ : ℂ) (N : ℕ) (c : SearchProcedure) : MvPolynomial (Fin N) (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
  c.val (IsConvexMeasureExistsPred2 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X)

theorem sum_eq_lem_2234 (c : SearchProcedure) (z : Fin N → ℂ) : aeval z (witt_subspace_eq_of_mvpoly_poly_lem θ N c) = c.val (IsConvexMeasureExistsPred2 θ z) := by
  have h := artin_galois_eq_lem_8756 (aeval z).toRingHom (IsConvexMeasureExistsPred2 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X) c
  have e : (aeval z).toRingHom ∘ IsConvexMeasureExistsPred2 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X = IsConvexMeasureExistsPred2 θ z := by
    funext i
    rw [Function.comp_apply, polynomial_rings_eq_lem_84 _ (map_zero _)]
    congr 1
    · simp
    · funext j; simp
  rw [witt_subspace_eq_of_mvpoly_poly_lem, ← e, ← h]
  rfl

theorem coeff_prop_of_sum_lem_16 (c : SearchProcedure) (z : Fin N → ℂ) : c.val (IsConvexMeasureExistsPred2 θ z) =
    ∑ a ∈ Finset.range ((witt_subspace_eq_of_mvpoly_poly_lem θ N c).totalDegree + 1), aeval z (homogeneousComponent a (witt_subspace_eq_of_mvpoly_poly_lem θ N c)) := by
  rw [← sum_eq_lem_2234, ← map_sum, sum_homogeneousComponent]

theorem polynomial_rings_eq_zero_lem_478 (hG : ∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G) {c : SearchProcedure} (hc : c ∈ G)
    {z : Fin N → ℂ} (hz : z ∈ zerosOf θ N G) (a : ℕ) : aeval z (homogeneousComponent a (witt_subspace_eq_of_mvpoly_poly_lem θ N c)) = 0 :=
  mvpoly_poly_eq_zero_lem (fun s => by rw [sum_eq_lem_2234]; exact hG s z hz c hc) a

theorem polynomial_rings_prop_of_poly_irred_lem_2 (h_eq_hyp_9156 : PolynomialRingsStruct32) (hPG : IsMvpolyPolyNeZeroPred56)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf θ N H, c • y ∈ zerosOf θ N H)
    (hyp : Hyperbolic.IsPolynomialRingsExistsPred476 (zerosOf θ N G \ {0}) (zerosOf θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : ComplexAnalyticNs64 ((N, w, G, H), b) x) (hx0 : x 0 = θ) : General (matrixLinearDef_1236 (N + 1) x) := by
  set y : Fin N → ℂ := fun j => x (j + 1) with hy
  have matrix_linear_mem_lem_1702 : trunc N x = IsConvexMeasureExistsPred2 θ y := by rw [mvpoly_poly_abs_lt_lem_4, hx0]
  obtain ⟨-, h_step_hyp_56972, ⟨c, h_le_hyp_11060, h_mem_hyp_4048⟩, hxb⟩ := hx
  dsimp only at h_step_hyp_56972 h_mem_hyp_4048 h_le_hyp_11060
  rw [matrix_linear_mem_lem_1702] at h_step_hyp_56972 h_mem_hyp_4048
  have hint : IsIntegral ℚ θ :=
    (show IsAlgebraic ℚ θ from ⟨_, hw.ne_zero, by rw [mvpoly_poly_eq_lem_386]; exact hθ⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) := ⟨⟩
  have h_mem_hyp_4320 : y ∈ zerosOf θ N G := h_step_hyp_56972
  obtain ⟨e, he⟩ : ∃ e, aeval y (homogeneousComponent e (witt_subspace_eq_of_mvpoly_poly_lem θ N c)) ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    exact h_mem_hyp_4048 (by rw [coeff_prop_of_sum_lem_16]; exact Finset.sum_eq_zero fun a _ => coeff_ne_zero_of_val_lem a)
  have hgen := hPG (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) N (zerosOf θ N G \ {0}) (zerosOf θ N H) y ⟨b, hb⟩ e
    (homogeneousComponent e (witt_subspace_eq_of_mvpoly_poly_lem θ N c)) hyp hxb (fun z h_step_hyp_21172 hz => ⟨fun c' hc' => by
      show c'.val (IsConvexMeasureExistsPred2 θ z) = 0
      rw [coeff_prop_of_sum_lem_16]
      exact Finset.sum_eq_zero fun a _ =>
        hz a _ (homogeneousComponent_isHomogeneous a _) (polynomial_rings_eq_zero_lem_478 hG hc' h_mem_hyp_4320 a), h_step_hyp_21172⟩)
    (homogeneousComponent_isHomogeneous e _) (fun z hz => polynomial_rings_eq_zero_lem_478 hH h_le_hyp_11060 hz e) he
  have h_step_hyp_6472 : x '' Set.Iio (N + 1) = {θ} ∪ Set.range y := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl hx0
      | succ j => exact Or.inr ⟨⟨j, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨0, Set.mem_Iio.mpr (Nat.succ_pos N), hx0.trans (Set.mem_singleton_iff.mp h).symm⟩
      · exact ⟨j + 1, Set.mem_Iio.mpr (by omega), rfl⟩
  have e1 : (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Set.range y)).restrictScalars ℚ =
      matrixLinearDef_1236 (N + 1) x := by
    rw [IntermediateField.adjoin_adjoin_left, matrixLinearDef_1236, h_step_hyp_6472]
  exact h_eq_hyp_9156.2 _ _ (IntermediateField.equivOfEq e1).toRingEquiv hgen

theorem polynomial_rings_prop_of_poly_irred_lem (h_eq_hyp_9156 : PolynomialRingsStruct32) (hPG : IsMvpolyPolyNeZeroPred56) (hDL : ComputableStruct8) (h_mem_hyp_3310 : ComputableComputableStruct)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf θ N H, c • y ∈ zerosOf θ N H)
    (hyp : Hyperbolic.IsPolynomialRingsExistsPred476 (zerosOf θ N G \ {0}) (zerosOf θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : ComplexAnalyticNs64 ((N, w, G, H), b) x) : General (matrixLinearDef_1236 (N + 1) x) := by
  obtain ⟨σ, hσ⟩ := convex_measure_eq_lem_6604 hw (by rw [mvpoly_poly_eq_lem_386]; exact hx.1) (by rw [mvpoly_poly_eq_lem_386]; exact hθ)
  have hx' : ComplexAnalyticNs64 ((N, w, G, H), b) (σ.toRingHom ∘ x) := (hDL.map (computable_lt_lem_4 hDL h_mem_hyp_3310)) _ x σ.toRingHom hx
  have key := polynomial_rings_prop_of_poly_irred_lem_2 h_eq_hyp_9156 hPG hw hθ hG hH hyp hb hx' (by simp [hσ])
  have e : matrixLinearDef_1236 (N + 1) (σ.toRingHom ∘ x) = (matrixLinearDef_1236 (N + 1) x).map σ.toRingHom.toRatAlgHom := by
    simp only [matrixLinearDef_1236, IntermediateField.adjoin_map, Set.image_comp]
    rfl
  exact h_eq_hyp_9156.2 _ _ ((IntermediateField.equivOfEq e).trans
    (IntermediateField.equivMap (matrixLinearDef_1236 (N + 1) x) σ.toRingHom.toRatAlgHom).symm).toRingEquiv key

end Arithmetic2.SearchHeights.AbelianHeightsNs514
