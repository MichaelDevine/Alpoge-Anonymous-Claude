module
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs708Inj30
import Proofs.ConvexMeasure.ConvexMeasureNs878ProdConvexMeasure624Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs382

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

theorem convex_measure_le_lem_86 {m g j b : ℕ} (hg : g < m) (hj : j < b / m) : g + m * j < b := by
  have h1 : m * (j + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hj
  have h2 : m * (b / m) ≤ b := Nat.mul_div_le b m
  nlinarith

theorem card_prod_zmod_le_lem {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)]
    (m : ℕ) [NeZero m] (γ : Pl → ZMod m) :
    Fintype.card Γ * ∏ π, (q π / m) ≤
      Fintype.card {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} := by
  classical
  let g : Γ × (∀ π, Fin (q π / m)) →
      {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} :=
    fun x => ⟨(fun π => (((γ π).val + m * (x.2 π : ℕ) : ℕ) : ZMod (q π)), x.1), by
      funext π
      have hlt : (γ π).val + m * (x.2 π : ℕ) < q π := convex_measure_le_lem_86 (ZMod.val_lt _) (x.2 π).2
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast
      simp [ZMod.natCast_self, ZMod.natCast_zmod_val]⟩
  have hg : Function.Injective g := by
    rintro ⟨y, j⟩ ⟨y', j'⟩ h
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h2 (funext fun π => ?_)
    have e := congrArg ZMod.val (congrFun h1 π)
    have hlt := convex_measure_le_lem_86 (ZMod.val_lt (γ π)) (j π).2
    have hlt' := convex_measure_le_lem_86 (ZMod.val_lt (γ π)) (j' π).2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at e
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using this

theorem sum_prod_le_lem_36 {ι : Type} (s : Finset ι) (a b : ι → ℝ) (polynomial_rings_eq_lem_496 : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) (hab : ∀ i ∈ s, 1 - a i ≤ b i) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => polynomial_rings_eq_lem_496 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, b i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => polynomial_rings_eq_lem_496 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hbj := hab j (Finset.mem_insert_self j s)
    have h_eq_hyp_4570 := hb1 j (Finset.mem_insert_self j s)
    have hc := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr h_eq_hyp_4570)
    nlinarith

theorem log_card_sum_le_lem_26 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem zmod_exists_of_log_card_lem {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl]
    [Fintype Γ] [Nonempty Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)] (m : ℕ) [NeZero m] (X : towerBound → ∀ π, ZMod (q π))
    (Y : towerBound → Γ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {τ L : ℝ} (hτ : ∑ π, (m : ℝ) / q π ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hL : Real.log (Fintype.card ((∀ π, ZMod (q π)) × Γ)) ≤ L) :
    ∃ (k : ℕ) (R : towerBound → Fin k), Loc R ∧
      dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 X Y)) (IsMvpolyPolyIdealEqZeroPred12 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R) ≤ 4 * coreArithmeticDef_620 τ L := by
  classical
  let f : (∀ π, ZMod (q π)) × Γ → (∀ π : Pl, ZMod m) := fun a π => (((a.1 π).val : ℕ) : ZMod m)
  have polynomial_rings_eq_lem_1442 : ∀ π, (0 : ℝ) < q π := fun π => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q π))
  have h_lt_hyp_344 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have matrix_linear_iff_lem_194 : ∀ π, (m : ℝ) / q π ≤ 1 / 2 := fun π =>
    ((Finset.single_le_sum (f := fun π => (m : ℝ) / q π) (fun i _ => by positivity) (Finset.mem_univ π)).trans
      hτ).trans hτ2
  have h_le_hyp_1382 : ∀ π, 2 * m ≤ q π := by
    intro π
    have h1 := matrix_linear_iff_lem_194 π
    rw [div_le_iff₀ (polynomial_rings_eq_lem_1442 π)] at h1
    have h2 : (2 * m : ℝ) ≤ q π := by linarith only [h1]
    exact_mod_cast h2
  have log_height_le_lem_26 : ∀ π, 1 ≤ q π / m := fun π =>
    (Nat.le_div_iff_mul_le h_lt_hyp_344).mpr (by have := h_le_hyp_1382 π; omega)
  set k : ℕ := Fintype.card Γ * ∏ π, (q π / m) with hk
  have schemes_curves_mem_lem_272 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun π _ => by have := log_height_le_lem_26 π; omega))
  haveI : Nonempty (Fin k) := ⟨⟨0, schemes_curves_mem_lem_272⟩⟩
  obtain ⟨ψ, hψ, h_step_hyp_10642⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs708.inj_eq_of_card_lem f k
    (fun γ => by convert card_prod_zmod_le_lem (Γ := Γ) (q := q) m γ using 1)
  obtain ⟨V, hV, h_step_hyp_33132⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs708.convex_measure_mem_of_inj_lem ψ hψ h
  have hpr := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs708.card_eq_of_inj_lem_4 ψ hψ h
  have hb : ∀ π, 1 - (m : ℝ) / q π ≤ (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π := by
    intro π
    have h1 : (q π : ℝ) < m * (((q π / m : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (q π) h_lt_hyp_344
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (polynomial_rings_eq_lem_1442 π)]
    linarith only [h1]
  have hb1 : ∀ π, (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π ≤ 1 := fun π =>
    (div_le_one (polynomial_rings_eq_lem_1442 π)).mpr (by exact_mod_cast Nat.mul_div_le (q π) m)
  have h_eq_hyp_4880 : (Fintype.card ((∀ π : Pl, ZMod m) × Fin k) : ℝ) / Fintype.card ((∀ π, ZMod (q π)) × Γ) =
      ∏ π, ((m : ℝ) * ((q π / m : ℕ) : ℝ) / q π) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_fin, hk]
    simp only [ZMod.card]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    have hQ : (0 : ℝ) < ∏ π, (q π : ℝ) := Finset.prod_pos fun π _ => polynomial_rings_eq_lem_1442 π
    field_simp
  have h_step_hyp_11258 : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 X Y ω ∉ Set.range ψ) ≤ τ := by
    rw [hpr, h_eq_hyp_4880]
    exact (sum_prod_le_lem_36 Finset.univ _ _ (fun π _ => by positivity) (fun π _ => hb1 π)
      (fun π _ => hb π)).trans hτ
  obtain ⟨val_fld_4958, polynomial_rings_le_lem_644, hI⟩ := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_prop_lem_866 hV
  refine ⟨k, Prod.snd ∘ V, polynomial_rings_le_lem_644.1, ?_⟩
  have h_poly_hyp_12 : Loc X := Loc.convex_measure_eq_lem_7476 h.1 (convex_measure_eq_lem_7102 X Y)
  have core_arithmetic_eq_lem_3242 : dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 X Y)) (IsMvpolyPolyIdealEqZeroPred12 W (ψ ∘ V)) ≤ 2 * coreArithmeticDef_620 τ L := by
    refine convex_measure_le_of_log_card_lem_4 W h.1 (Loc.comp hV.1 ψ) ((log_card_sum_le_lem_26 ?_).trans h_step_hyp_11258) hτ2 hL
    intro ω coeff_ne_zero_of_val_lem hmem
    exact coeff_ne_zero_of_val_lem (h_step_hyp_33132 ω hmem).symm
  have hcM : Fintype.card (∀ π : Pl, ZMod m) ≤ Fintype.card ((∀ π, ZMod (q π)) × Γ) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    calc ∏ h_step_hyp_26946 : Pl, m ≤ ∏ π, q π := Finset.prod_le_prod fun π _ => by
            have := h_le_hyp_1382 π; omega
      _ ≤ (∏ π, q π) * Fintype.card Γ := Nat.le_mul_of_pos_right _ Fintype.card_pos
  have h_eq_hyp_9294 : Real.log (Fintype.card (∀ π : Pl, ZMod m)) ≤ L :=
    (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcM)).trans hL
  have has_deriv_eq_lem_62 : dist (IsMvpolyPolyIdealEqZeroPred12 W (Prod.fst ∘ V)) (IsMvpolyPolyIdealEqZeroPred12 W (fun o π => (((X o π).val : ℕ) : ZMod m))) ≤ 2 * coreArithmeticDef_620 τ L := by
    refine convex_measure_le_of_log_card_lem_4 W val_fld_4958.1 (Loc.comp h_poly_hyp_12 fun x π => (((x π).val : ℕ) : ZMod m))
      ((log_card_sum_le_lem_26 ?_).trans h_step_hyp_11258) hτ2 h_eq_hyp_9294
    intro ω coeff_ne_zero_of_val_lem hmem
    apply coeff_ne_zero_of_val_lem
    have e1 := h_step_hyp_10642 (V ω)
    rw [h_step_hyp_33132 ω hmem] at e1
    exact e1.symm
  have h_mem_hyp_1128 : IsMvpolyPolyIdealEqZeroPred12 W (ψ ∘ V) = IsMvpolyPolyIdealEqZeroPred12 W (Prod.fst ∘ V) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (Prod.snd ∘ V) := by
    rw [convex_measure_eq_lem_5488 (W := W) (Z := ψ ∘ V) (Z' := V) (convex_measure_exists_lem_434 V ψ) (fun ω ω' e => hψ e)]
    exact (convex_measure_eq_zero_lem_1022 (W := W) hI).1
  calc dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 X Y)) (IsMvpolyPolyIdealEqZeroPred12 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (Prod.snd ∘ V))
      ≤ dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 X Y)) (IsMvpolyPolyIdealEqZeroPred12 W (ψ ∘ V)) +
          dist (IsMvpolyPolyIdealEqZeroPred12 W (ψ ∘ V)) (IsMvpolyPolyIdealEqZeroPred12 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (Prod.snd ∘ V)) :=
        dist_triangle _ _ _
    _ ≤ 2 * coreArithmeticDef_620 τ L + (2 * coreArithmeticDef_620 τ L + 0) := by
        refine add_le_add core_arithmetic_eq_lem_3242 ?_
        rw [h_mem_hyp_1128]
        refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add has_deriv_eq_lem_62 ?_)
        rw [dist_self]
    _ = 4 * coreArithmeticDef_620 τ L := by ring

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs382
