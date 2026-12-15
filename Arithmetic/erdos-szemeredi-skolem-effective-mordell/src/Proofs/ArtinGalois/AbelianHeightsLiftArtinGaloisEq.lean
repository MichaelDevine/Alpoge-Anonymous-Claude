module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix
public import Proofs.CombinatoricsGraph.AbelianHeightsAnalyticMvpolyPoly760
public import Proofs.ComplexAnalytic.AbelianHeightsAnalyticEqMvpoly
public import Proofs.ConvexMeasure.AbelianHeightsAbsEqZero
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
public import Proofs.MatrixLinear.AbelianHeightsSumLeMatrixPart2
public import Proofs.ComplexAnalytic.AbelianHeightsMvpolyPolyEqPart3
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

private lemma artin_galois_eq_of_matrix_lem_12 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    mvpolyPolyIdealDef_146 L i τ M (Equiv.refl _) (fun _ => 1) = mvpolyPolyIdealDef_176 L i τ M := by
  unfold mvpolyPolyIdealDef_146 mvpolyPolyIdealDef_176
  congr 2
  funext c z
  simp

private lemma artin_galois_prop_of_mvpoly_poly_lem_164 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) :
    CombinatoricsGraphAnalyticNs4.MatrixLinearNs708 i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (matrix_linear_eq_lem_6734 g M τ hτ c).differentiableOn,
    complex_analytic_eq_lem_360 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448 g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (CoreArithmeticNs3768 g M) L' →ₐ[L'] F'}

private lemma mvpoly_poly_eq_lem_1314 (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    CombinatoricsGraphAnalyticNs4.mvpolyPolyDef_760 i' τ (MvPolynomial.map (algebraMap L L') P) z =
      CombinatoricsGraphAnalyticNs4.mvpolyPolyDef_760 i τ P z := by
  simp only [CombinatoricsGraphAnalyticNs4.mvpolyPolyDef_760, mvpolyPolyDef_88, MvPolynomial.eval₂_map, hi]

private lemma mvpoly_poly_iff_lem_18 (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ mvpolyPolyIdealDef_176 L' i' τ M ↔
      P ∈ mvpolyPolyIdealDef_176 L i τ M := by
  simp only [mvpolyPolyIdealDef_176, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma mvpoly_poly_iff_lem_4 (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ')
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from h_le_hyp_10960,
    show RingHom.ker ρ = _ from hρ]
  exact mvpoly_poly_iff_lem_18 hi P

private def mvpolyPolyDef_1382 (hM : 0 < M) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (CoreArithmeticNs3768 g M) L' →ₐ[L'] F') (k : mvpolyPolyDef_804 hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (CombinatoricsGraphAnalyticNs4.mvpoly_poly_ne_zero_lem_52 k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (CombinatoricsGraphAnalyticNs4.mvpoly_poly_ne_zero_lem_52 k).choose_spec.choose)

private lemma mvpoly_poly_eq_lem_2112 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ')
    (k : mvpolyPolyDef_804 hM ρ) {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    mvpolyPolyDef_1382 hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold mvpolyPolyDef_1382
  generalize_proofs h
  obtain ⟨h_step_hyp_43780, hk₀⟩ := h.choose_spec.choose_spec
  have h_eq_hyp_5286 := (mvpoly_poly_iff_lem_4 hi hρ h_le_hyp_10960 h.choose_spec.choose).not.mpr h_step_hyp_43780
  have hQ' := (mvpoly_poly_iff_lem_4 hi hρ h_le_hyp_10960 Q).not.mpr hQ
  rw [div_eq_div_iff h_eq_hyp_5286 hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff h_step_hyp_43780 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (mvpoly_poly_iff_lem_4 hi hρ h_le_hyp_10960 _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def artinGaloisDef_1196 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ') :
    mvpolyPolyDef_804 hM ρ →+* F' where
  toFun := mvpolyPolyDef_1382 hM ρ ρ'
  map_one' := by
    change mvpolyPolyDef_1382 hM ρ ρ' 1 = 1
    rw [mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change mvpolyPolyDef_1382 hM ρ ρ' (a * b) = mvpolyPolyDef_1382 hM ρ ρ' a * mvpolyPolyDef_1382 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := CombinatoricsGraphAnalyticNs4.mvpoly_poly_ne_zero_lem_52 a
    obtain ⟨P', Q', hQ', hb⟩ := CombinatoricsGraphAnalyticNs4.mvpoly_poly_ne_zero_lem_52 b
    rw [mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 a hQ ha, mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 b hQ' hb,
      mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change mvpolyPolyDef_1382 hM ρ ρ' 0 = 0
    rw [mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change mvpolyPolyDef_1382 hM ρ ρ' (a + b) = mvpolyPolyDef_1382 hM ρ ρ' a + mvpolyPolyDef_1382 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := CombinatoricsGraphAnalyticNs4.mvpoly_poly_ne_zero_lem_52 a
    obtain ⟨P', Q', hQ', hb⟩ := CombinatoricsGraphAnalyticNs4.mvpoly_poly_ne_zero_lem_52 b
    have h_eq_hyp_5318 := (mvpoly_poly_iff_lem_4 hi hρ h_le_hyp_10960 Q).not.mpr hQ
    have h_eq_hyp_9636 := (mvpoly_poly_iff_lem_4 hi hρ h_le_hyp_10960 Q').not.mpr hQ'
    rw [mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 a hQ ha, mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 b hQ' hb,
      mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ h_eq_hyp_5318 h_eq_hyp_9636]
    simp only [map_add, map_mul]
    ring

private lemma artin_galois_prop_lem_884 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ') (a : L) :
    artinGaloisDef_1196 (hM := hM) hi hρ h_le_hyp_10960 (algebraMap L (mvpolyPolyDef_804 hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change mvpolyPolyDef_1382 hM ρ ρ' _ = _
  rw [mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma artin_galois_prop_lem_1768 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ') (c : CoreArithmeticNs3768 g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ mvpolyPolyDef_804 hM ρ) :
    artinGaloisDef_1196 (hM := hM) hi hρ h_le_hyp_10960 ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change mvpolyPolyDef_1382 hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (CoreArithmeticNs3768 g M) L) = 0
  · have h_deriv_hyp_28 := (mvpoly_poly_iff_lem_4 hi hρ h_le_hyp_10960 _).mpr h0
    rw [MvPolynomial.map_X] at h_deriv_hyp_28
    rw [mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 _ (P := 0) (Q := 1) (by simp) (by simp [h0]), h_deriv_hyp_28]
    simp
  · rw [mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma artin_galois_mem_lem_1268 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ')
    (k : mvpolyPolyDef_804 hM ρ) : artinGaloisDef_1196 hi hρ h_le_hyp_10960 k ∈ mvpolyPolyDef_804 hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := artin_galois_prop_lem_1768 (hM := hM) hi hρ h_le_hyp_10960 c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        mvpolyPolyDef_804 hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : mvpolyPolyDef_804 hM ρ) =
      algebraMap L (mvpolyPolyDef_804 hM ρ) a from rfl, artin_galois_prop_lem_884 hi hρ h_le_hyp_10960]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : mvpolyPolyDef_804 hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : mvpolyPolyDef_804 hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : mvpolyPolyDef_804 hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def artinGaloisDef_690 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ') :
    mvpolyPolyDef_804 hM ρ →+* mvpolyPolyDef_804 hM ρ' :=
  (artinGaloisDef_1196 hi hρ h_le_hyp_10960).codRestrict _ (artin_galois_mem_lem_1268 hi hρ h_le_hyp_10960)

private lemma artin_galois_eq_lem_8870 {hM : 0 < M} (hτ : Siegel τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ')
    (k : mvpolyPolyDef_804 hM ρ) :
    ∀ᵐ z, CombinatoricsGraphAnalyticNs4.mvpolyPolyDef_244 i' τ ρ' ((artinGaloisDef_690 hi hρ h_le_hyp_10960 k : _) : F') z =
      CombinatoricsGraphAnalyticNs4.mvpolyPolyDef_244 i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := CombinatoricsGraphAnalyticNs4.mvpoly_poly_ne_zero_lem_52 k
  have hQ' := (mvpoly_poly_iff_lem_4 hi hρ h_le_hyp_10960 Q).not.mpr hQ
  have h1 := CombinatoricsGraphAnalyticNs4.combinatorics_graph_eventually_of_mvpoly_poly_lem (artin_galois_prop_of_mvpoly_poly_lem_164 hτ hρ) hQ hk
  have h2 := CombinatoricsGraphAnalyticNs4.combinatorics_graph_eventually_of_mvpoly_poly_lem (artin_galois_prop_of_mvpoly_poly_lem_164 hτ h_le_hyp_10960) hQ'
    (k := ((artinGaloisDef_690 hi hρ h_le_hyp_10960 k : _) : F')) (mvpoly_poly_eq_lem_2112 hi hρ h_le_hyp_10960 k hQ hk)
  refine CombinatoricsGraphAnalyticNs4.combinatorics_graph_prop_lem_462 ?_
  filter_upwards [h1, h2] with z matrix_linear_eq_lem_13028 hz2
  rw [hz2.2, matrix_linear_eq_lem_13028.2, mvpoly_poly_eq_lem_1314 hi, mvpoly_poly_eq_lem_1314 hi]

end Lift

private lemma artin_galois_prop_of_sum_lem_4 {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (coeff_ne_zero_of_val_lem : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, prop_fld_236⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
  have h_step_hyp_57724 : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (h_step_hyp_57724 j₀)).mul (h_step_hyp_57724 j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ prop_fld_236, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma artin_galois_finite_lem_18 {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma artin_galois_prop_lem_76 (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma MvpolyPolyMatrixStruct28 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (mvpolyPolyIdealDef_176 L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), IsMvpolyPolyPropPred40 L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (CoreArithmeticNs3768 g M) L ⧸ mvpolyPolyIdealDef_176 L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (CoreArithmeticNs3768 g M) L ⧸ mvpolyPolyIdealDef_176 L i τ M)
      (FractionRing (MvPolynomial (CoreArithmeticNs3768 g M) L ⧸ mvpolyPolyIdealDef_176 L i τ M))).comp
      (Ideal.Quotient.mkₐ L (mvpolyPolyIdealDef_176 L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma artin_galois_prop_of_mvpoly_poly_lem_150 {g M : ℕ} (hM : 0 < M) (h_step_hyp_21822 : IsMvpolyPolyMatrixEqPred16 g M hM)
    (h_step_hyp_56150 : IsMvpolyPolyIdealExistsPred6 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : CoreArithmeticNs3768 g M → L}
    (hy : IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (CoreArithmeticNs3768 g M) L' →ₐ[L'] F'} (h_le_hyp_10960 : IsMvpolyPolyPropPred40 L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → mvpolyPolyDef_804 hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : mvpolyPolyDef_804 hM ρ) : F) z = 0) :
    ∃ e : Fin n → mvpolyPolyDef_804 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : IsAbelianHeightsExistsPred10 i' (matrixDef_668 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have h_step_hyp_50860 : IsMatrixPropPred16 L' i' τ M := by
    refine le_antisymm ?_ (h_step_hyp_56150 τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [mvpolyPolyIdealDef_176, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * mvpolyPolyDef_1036 i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((artinGaloisDef_690 hi hρ h_le_hyp_10960 (r j) : mvpolyPolyDef_804 hM ρ') : F') z = 0 := by
    have core_arithmetic_eq_lem_7230 := ae_all_iff.mpr fun j => artin_galois_eq_lem_8870 hτ hi hρ h_le_hyp_10960 (r j)
    filter_upwards [hz, core_arithmetic_eq_lem_7230] with z matrix_linear_eq_lem_13028 hz2
    simp only [CombinatoricsGraphAnalyticNs4.mvpolyPolyDef_244] at hz2
    simp only [hz2]
    exact matrix_linear_eq_lem_13028
  have det_exists_lem_30 : RingHom.ker ρ' = mvpolyPolyIdealDef_146 L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [artin_galois_eq_of_matrix_lem_12]
    exact h_le_hyp_10960
  obtain ⟨e', halg, coeff_ne_zero_of_val_lem, hsum⟩ := h_step_hyp_21822 τ hτ L' i' _ hy' h_step_hyp_50860 F' ρ' h_le_hyp_10960 i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) det_exists_lem_30 n (fun j => artinGaloisDef_690 hi hρ h_le_hyp_10960 (r j)) c hc hz'
  let _ : Algebra (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ') :=
    (artinGaloisDef_690 hi hρ h_le_hyp_10960).toAlgebra
  have hΦ : ∀ a, algebraMap (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ')
      (algebraMap L (mvpolyPolyDef_804 hM ρ) a) =
      algebraMap L' (mvpolyPolyDef_804 hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (artin_galois_prop_lem_884 hi hρ h_le_hyp_10960 a)
  have htop : ∀ y : mvpolyPolyDef_804 hM ρ', y ∈ IntermediateField.adjoin
      (mvpolyPolyDef_804 hM ρ) (Set.range (algebraMap L' (mvpolyPolyDef_804 hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : mvpolyPolyDef_804 hM ρ) using 1
      exact Subtype.ext (artin_galois_prop_lem_1768 hi hρ h_le_hyp_10960 c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := artin_galois_finite_lem_18 hΦ htop
  have : CharZero (mvpolyPolyDef_804 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (mvpolyPolyDef_804 hM ρ)).injective
  exact artin_galois_prop_of_sum_lem_4 hΦ r e' halg coeff_ne_zero_of_val_lem hsum

theorem artin_galois_eq_lem_3476 : IsMatrixLinearExistsPred268 := by
  intro h_le_hyp_8720 h_step_hyp_61058 g
  obtain ⟨M₁, hM₁, h_step_hyp_21822⟩ := h_le_hyp_8720 g
  obtain ⟨M₂, hM₂, h_step_hyp_56150⟩ := h_step_hyp_61058 g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := artin_galois_prop_lem_76 L i (M ^ 2)
  obtain ⟨F', _, _, ρ', h_le_hyp_10960⟩ := MvpolyPolyMatrixStruct28 L' i' τ M
    (complex_analytic_eq_lem_620 matrix_linear_eq_lem_8244 g M L' i' τ hτ)
  exact artin_galois_prop_of_mvpoly_poly_lem_150 hM (h_step_hyp_21822 M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (h_step_hyp_56150 M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ h_le_hyp_10960 r c hc hz

end Arithmetic2.AbelianHeights
