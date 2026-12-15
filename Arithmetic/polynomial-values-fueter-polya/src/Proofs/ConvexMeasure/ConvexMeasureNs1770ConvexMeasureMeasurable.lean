module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770AbsZmod16
import Proofs.ConvexMeasure.ConvexMeasureNs192ExpLe522
import Proofs.MatrixLinear.ConvexMeasureNs192MatrixLinear122
import Proofs.CoreArithmetic.ConvexMeasureNs192CoreArithmetic610
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}

private theorem convex_measure_prop_of_measurable_lem_108 {Ω L : Type} [MeasurableSpace Ω] [CoreArithmeticExtendNs4 L] (C : ConvexMeasureNs992 Ω L) {x x' : FilteredRingGrading L}
    (o : FilteredRingGrading.ConvexMeasureShiftNs x x') (h : ∀ F, MeasurableSet F → FilteredRingGrading.ConvexMeasureShiftNs2 x x' (C.cell F)) (c : ℝ) : C.ConvexMeasureShiftNs2 (x.step c) := by
  refine (C.convex_measure_iff_lem_22 _).2 fun f => ((C.convex_measure_eq_lem_7482 f).polynomial_rings_iff_lem_330 x).2 ?_ c
  have polynomial_rings_prop_lem_2038 : ∀ g, tensorLiouvilleDef_126 x (C.core_arithmetic_eq_of_matrix_lem_476 g) + tensorLiouvilleDef_126 x' (C.core_arithmetic_eq_of_matrix_lem_476 g) = 0 := fun g => by
    rw [convex_measure_eq_lem_500 x, convex_measure_eq_lem_500 x']
    exact (o.polynomial_rings_iff_lem_330 _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [polynomial_rings_prop_lem_2038 f, polynomial_rings_prop_lem_2038 (-f), (C.convex_measure_eq_lem_7482 f).convex_measure_iff_lem_230 x, (C.convex_measure_eq_lem_7482 f).convex_measure_iff_lem_230 x']

namespace ArtinGaloisNs2300
open ConvexMeasureNs192
variable (d : ArtinGaloisNs2300 ζ κ j E)

private theorem convex_measure_eq_lem_256 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) i)) = ζ E (coreArithmeticDef_610 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [submodule_le_lem_56, (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.bot, core_arithmetic_eq_zero_lem_144, sum_eq_zero_lem_134 h d.deriv_norm_eventually_lem, artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_zero_lem_734]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [core_arithmetic_eq_lem_15962 h d.deriv_norm_eventually_lem _ ⟨i, lt⟩, zmodZmodDef] using d.b.zmod_le_fld_2 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem convex_measure_eq_lem_7422 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) (i + 1))) = ζ E (coreArithmeticDef_610 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.abelianHeightsDef_790 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (core_arithmetic_eq_lem_15962 h d.deriv_norm_eventually_lem (β, true) ⟨i, _⟩).symm

private theorem convex_measure_eq_of_zmod_lem_112 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.convexMeasureDef_42 β z).up = artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0 + z • convexMeasureDef_40 1) (j β + 1))) :=
  congrArg (artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β)) ((d.b.X β).zmod_eq_lem_862 z)

private theorem abs_eq_lem_1072 (β : σ) : (d.convexMeasureDef_42 β 0).up = artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (j β + 1))) := by
  rw [convex_measure_eq_of_zmod_lem_112, _root_.zero_smul, add_zero]

private def convex_measure_le_lem_54 : σ × Bool → ConvexMeasureCellNs8 W.M
  | (β, false) => d.convexMeasureDef_42 β 0
  | (β, true) => d.convexMeasureDef_36 β

private theorem convex_measure_prop_of_abs_lem_18 : ∀ q, (d.convex_measure_le_lem_54 q).up = ζ E (coreArithmeticDef_610 n q (j q.1 + 1))
  | (β, false) => (d.abs_eq_lem_1072 β).trans (d.convex_measure_eq_lem_256 β le_rfl)
  | (β, true) => d.convex_measure_eq_lem_7422 β le_rfl

private def MatrixLinearNs730 : ConvexMeasureNs992 (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.tensorLiouvilleDef_10 (flat σ) (flat σ).measurable

private theorem convex_measure_eq_lem_4896 : ∃ f : σ × Bool → Lp ℝ 2 d.MatrixLinearNs730.ν,
    (∀ q, f q =ᵐ[d.MatrixLinearNs730.ν] fun x => x q) ∧ ∀ q, d.MatrixLinearNs730.core_arithmetic_eq_of_matrix_lem_476 (f q) = ζ E (coreArithmeticDef_610 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.MatrixLinearNs730.cell {x | a ≤ x q} = (d.convex_measure_le_lem_54 q).up.step a ∧ d.MatrixLinearNs730.cell {x | a ≤ -x q} = (d.convex_measure_le_lem_54 q).deriv_norm_integral_le_lem_2.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.convex_measure_eq_lem_5328.abs_le_fld_12 β a, d.convex_measure_eq_lem_5328.abs_le_fld_6 β a⟩
    · exact ⟨d.convex_measure_eq_lem_5328.abs_le_fld_10 β a, d.convex_measure_eq_lem_5328.abs_le_fld_18 β a⟩
  choose f hf core_arithmetic_eq_of_matrix_lem_476 _ using FilteredRingGrading.convex_measure_eq_lem_4896 d.MatrixLinearNs730 cells
  exact ⟨f, hf, fun q => (core_arithmetic_eq_of_matrix_lem_476 q).trans (d.convex_measure_prop_of_abs_lem_18 q)⟩

include d in
private theorem convex_measure_eq_lem_5870 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    PolynomialRingsNs74 (b • ζ E w ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun q => a q • ζ E (coreArithmeticDef_610 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.deriv_norm_eventually_lem, ← sum_mem_lem_702 h d.deriv_norm_eventually_lem, ← h.add E _ _ d.deriv_norm_eventually_lem]
  exact d.ex.normal E _ d.deriv_norm_eventually_lem

include d in
private theorem convex_measure_eq_lem_2344 (q q' : σ × Bool) : tensorLiouvilleDef_126 (ζ E (coreArithmeticDef_610 n q (j q.1 + 1))) (ζ E (coreArithmeticDef_610 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem convex_measure_eq_lem_7630 : d.MatrixLinearNs730.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, core_arithmetic_eq_of_matrix_lem_476⟩ := d.convex_measure_eq_lem_4896
  rw [convex_measure_eq_lem_298 d.MatrixLinearNs730 hf core_arithmetic_eq_of_matrix_lem_476 (fun a => by simpa using d.convex_measure_eq_lem_5870 0 a 0) fun q q' ne => by simp [d.convex_measure_eq_lem_2344, ne]]
  simp only [← convex_measure_eq_zero_lem_266, d.convex_measure_eq_lem_2344, ite_true]

theorem schemes_curves_eq_lem_2 : d.C.ν = convexMeasureDef_662 j κ := (flat σ).map_measurableEquiv_injective (d.convex_measure_eq_lem_7630.trans (convex_measure_eq_lem_7526 j κ).symm)

private theorem measurable_eq_lem_124 (β : σ) : artinGaloisDef_1050 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.convexMeasureDef_42 β (p ^ j β)).up := by
  rw [d.convex_measure_eq_lem_4776, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem convex_measure_eq_of_measurable_lem_64 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (artinGaloisDef_1050 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (artinGaloisDef_1050 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (polynomial_rings_eq_lem_2610 ⁻¹' F) ⊔
        (artinGaloisDef_1050 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (polynomial_rings_eq_lem_2610 ⁻¹' F)ᶜ := by
  rw [d.measurable_eq_lem_124]
  exact convex_measure_prop_of_measurable_lem_108 (d.C.tensorLiouvilleDef_10 polynomial_rings_eq_lem_2610 measurable_abs_eq_lem) (d.convexMeasureDef_42 β _).matrix_linear_eq_lem_3368 (fun _ => d.convex_measure_prop_of_measurable_zmod_lem_16 β _) c F hF
def convexMeasureDef_18 (β : σ) : W.M.F := artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (j β)) ⊞₂ (d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) 1))
private theorem convex_measure_eq_lem_3470 (β : σ) : d.convexMeasureDef_18 β = artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (matrixLinearDef_122 p (j β))) :=
  congrArg (artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β)) (zmod_eq_lem_964 (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722)
theorem artin_galois_le_lem_818 (β : σ) : (d.convexMeasureDef_42 β 0).up ⊞₂ (d.convexMeasureDef_42 β (p ^ j β)).up = d.convexMeasureDef_18 β ⊞₂ (d.convexMeasureDef_42 β 0).up := by
  rw [abs_eq_lem_1072, convex_measure_eq_of_zmod_lem_112, convex_measure_eq_lem_3470, ← ConvexMeasureNs826.convex_measure_eq_lem_1150, ← ConvexMeasureNs826.convex_measure_eq_lem_1150, zmod_eq_lem_718 (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722]

private theorem convex_measure_prop_lem_660 (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    FilteredRingGrading.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β') ((d.b.X β').ζ (mvpolyPolyDef_42 (convexMeasureDef_40 l) (j β' + 1)))) (artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β') ((d.b.X β').ζ (hyp 1 l)))
      (d.convexMeasureDef_18 β) := by
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs ((d.b.X β').ζ (mvpolyPolyDef_42 (convexMeasureDef_40 l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_3368 (.inl (submodule_eq_lem_286 _ _)) (.inr (submodule_eq_lem_464 1 l)) (matrix_linear_eq_lem_1652 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p (j β')) ▸ matrix_linear_eq_lem_7954 1 l)
  rw [convex_measure_eq_lem_3470]
  rcases eq_or_ne β β' with rfl | ne
  · exact convex_measure_prop_lem_716 _ _ matrix_linear_eq_lem_3368 (matrix_linear_prop_lem_648 (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722 hl)
  · rw [(convex_measure_eq_lem_2072 _ _ matrix_linear_eq_lem_3368).polynomial_rings_iff_lem_330, d.b.matrix_linear_eq_zero_lem_1342 _ _ _ _ ne (.inl prime_le_lem_112) (.inl (submodule_eq_lem_286 _ _)),
      d.b.matrix_linear_eq_zero_lem_1342 _ _ _ _ ne (.inl prime_le_lem_112) (.inr (submodule_eq_lem_464 1 l)), add_zero]

theorem convex_measure_eq_lem_4394 (β : σ) (a : ℝ) : d.C.ConvexMeasureShiftNs2 ((d.convexMeasureDef_18 β).step a) :=
  d.convex_measure_eq_lem_5328.polynomial_rings_prop_lem_2038 _ fun β' => ⟨by
    rw [ConvexMeasureCellNs8.ConvexMeasureShiftNs2, abs_eq_lem_1072]
    exact d.convex_measure_prop_lem_660 β β' (.inl rfl) a, d.convex_measure_prop_lem_660 β β' (.inr rfl) a⟩

private def convexMeasureDef_776 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  coreArithmeticDef_610 n (β, false) (j β) + coreArithmeticDef_610 n (β, true) 1 + coreArithmeticDef_610 n (β, false) (j β + 1)

private theorem convex_measure_eq_lem_2764 (β : σ) : d.convexMeasureDef_18 β ⊞₂ (d.convexMeasureDef_42 β 0).up = ζ E (convexMeasureDef_776 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [convexMeasureDef_18, artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150, convexMeasureDef_776, h.add E _ _ d.deriv_norm_eventually_lem, h.add E _ _ d.deriv_norm_eventually_lem, ← d.convex_measure_eq_lem_256 β (j β).le_succ,
    ← d.convex_measure_eq_lem_7422 β (Nat.zero_le _), ← d.convex_measure_eq_lem_256 β le_rfl, abs_eq_lem_1072]

private theorem convex_measure_eq_lem_6714 (β : σ) (a : ℝ) : d.MatrixLinearNs730.ConvexMeasureShiftNs2 ((ζ E (convexMeasureDef_776 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, core_arithmetic_eq_of_matrix_lem_476⟩ := d.convex_measure_eq_lem_4896
  rw [← d.convex_measure_eq_lem_2764, show (d.convexMeasureDef_42 β 0).up = _ from d.convex_measure_prop_of_abs_lem_18 (β, false), ← core_arithmetic_eq_of_matrix_lem_476]
  exact (d.MatrixLinearNs730.convex_measure_eq_lem_1386 (fun b G hG => d.convex_measure_eq_lem_4394 β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def sumDef_248 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_eq_lem_1546 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, sumDef_248 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [sumDef_248, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem convex_measure_eq_lem_2652 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : tensorLiouvilleDef_126 (ζ E (coreArithmeticDef_610 n q i)) (ζ E (convexMeasureDef_776 n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [convexMeasureDef_776, core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem, core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem, core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ hi (d.lt β).le,
    core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ hi (d.lt β)]

include d in
private theorem convex_measure_eq_lem_5584 (β : σ) (q : σ × Bool) :
    tensorLiouvilleDef_126 (ζ E (coreArithmeticDef_610 n q (j q.1 + 1))) (ζ E (convexMeasureDef_776 n j β)) = sumDef_248 j β q * ((j q.1 + 1) * κ) := by
  rw [d.convex_measure_eq_lem_2652 β q (d.lt _), sumDef_248, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem convex_measure_eq_lem_2950 (β : σ) : norm_integral_eq_of_measurable_lem (ζ E (convexMeasureDef_776 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← convex_measure_eq_zero_lem_266]
  nth_rw 2 [convexMeasureDef_776]
  rw [core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem, core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem]
  simp only [convex_measure_eq_lem_500 (ζ E (convexMeasureDef_776 n j β))]
  rw [d.convex_measure_eq_lem_2652 β _ (d.lt β).le, d.convex_measure_eq_lem_2652 β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.convex_measure_eq_lem_2652 β _ (d.lt β)]
  simp
  ring

private theorem sum_eq_lem_638 (β : σ) :
    ∑ q, sumDef_248 j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, sum_eq_lem_1546]
  simp [sumDef_248]
  field_simp
  ring

theorem exp_le_of_measurable_lem (β : σ) (A : Set (ConvexMeasureSitesNs σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    matrixLinearDef_900 (d.C.cell A ⊓ (artinGaloisDef_1050 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, core_arithmetic_eq_of_matrix_lem_476⟩ := d.convex_measure_eq_lem_4896
  obtain ⟨μ, _, fst, h_measurable_hyp_40, law⟩ := measurable_eq_lem_182 d.MatrixLinearNs730 hf core_arithmetic_eq_of_matrix_lem_476 (d.convex_measure_eq_lem_6714 β) (d.convex_measure_eq_lem_5870 _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have mvpoly_poly_exists_lem_126 : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.convexMeasureDef_42 β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (convexMeasureDef_776 n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.convexMeasureDef_42 β 0).up.step a := by
      rw [← d.convex_measure_eq_lem_5328.abs_le_fld_12]
      exact d.C.convex_measure_le_of_measurable_lem_48 hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.convex_measure_eq_lem_2764, ← d.artin_galois_le_lem_818]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (FilteredRingGrading.convex_measure_le_lem_2472 _ _ a a'))
  have tail := convex_measure_prop_of_measurable_sum_lem_6 μ (v := fun q => (j q.1 + 1) * κ) (r := sumDef_248 j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [sum_eq_lem_638]; nlinarith [mvpoly_poly_exists_lem_126.1]) (by positivity)
    (by rw [sum_eq_lem_638]; nlinarith [mvpoly_poly_exists_lem_126.2])
    (fun c b => by simpa only [d.convex_measure_eq_lem_2344, d.convex_measure_eq_lem_5584, d.convex_measure_eq_lem_2950, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [sum_eq_lem_1546]; exact (h _ hx).2
  rw [h_measurable_hyp_40 _ _ hA', fst, show d.MatrixLinearNs730.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.MatrixLinearNs730.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.measurable_eq_lem_124]
  exact (ConvexMeasureNs2062.convex_measure_le_lem_2072 inside).trans tail
def polynomial_rings_eq_lem_2166 : CoreArithmeticNs1034 p W.M j κ where
  C := d.C
  law := d.schemes_curves_eq_lem_2
  Y z s t := (artinGaloisDef_1050 ζ j E z s t).step
  matrix_lt_lem_96 := d.abs_le_lem_2144
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.polynomial_rings_exists_lem z h)
  move := d.move
  convex_measure_eq_of_measurable_lem_64 := d.convex_measure_eq_of_measurable_lem_64
  meet := d.exp_le_of_measurable_lem
end ArtinGaloisNs2300

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
