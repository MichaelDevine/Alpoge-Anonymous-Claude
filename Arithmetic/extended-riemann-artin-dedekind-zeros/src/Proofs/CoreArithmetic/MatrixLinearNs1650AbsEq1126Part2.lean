module
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRingsMemPart2
public import Proofs.ConvexMeasure.MatrixLinearNs2544MatrixEqPred40Part2
import Proofs.MatrixLinear.MatrixLinearNs1650AbsMem326Part2
import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
import Proofs.MatrixLinear.MatrixLinearNs2544MatrixLinearEqPart2

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D)
  {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : ConvexMeasureSitesNs2 p γ lam)
namespace WittSubspaceNs1120
include ok

theorem abs_eq_lem_1126 (g : MatrixLinearNs806 p m) : CoreArithmeticNs488 {y | Cone (S.IsMatrixLinearExistsPred624 γ lam ι '' {N | MatrixLinearNs30 g N}) y} where
  zero := .zero
  smul c _ h := .smul c h
  box _ h _ h' := .box h h'
  add x hx y hy z hz := by
    obtain ⟨d, submoduleDef_50, hx, hy, hz⟩ := ((matrix_linear_eventually_lem_112 g).and ((S.matrix_linear_eventually_of_abs_lem ok hx).and
      ((S.matrix_linear_eventually_of_abs_lem ok hy).and (S.matrix_linear_eventually_of_abs_lem ok hz)))).exists
    exact (S.matrix_linear_eq_lem_3120 ok submoduleDef_50).add x hx y hy z hz

theorem core_arithmetic_eq_of_abs_lem_40 (g : MatrixLinearNs806 p m) (y : W.M.F) (h : Cone (S.IsMatrixLinearExistsPred624 γ lam ι '' {N | MatrixLinearNs30 g N}) y) :
    PolynomialRingsNs74 y := by
  obtain ⟨d, submoduleDef_50, hy⟩ := ((matrix_linear_eventually_lem_112 g).and (S.matrix_linear_eventually_of_abs_lem ok h)).exists
  exact S.matrix_linear_eq_lem_4974 ok submoduleDef_50 hy

theorem convex_measure_exists_lem_304 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ o, FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred624 γ lam ι (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j') ∨ MatrixLinearNs2552 1 l N →
      FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred624 γ lam ι (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  have line : ∀ {i}, i ≤ m + 1 → S.IsMatrixLinearExistsPred624 γ lam ι (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) i) =
      S.G γ (m + 1) i (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := fun hi =>
      (S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _)).trans (S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 hi)
  obtain ⟨o, matrix_linear_eq_lem_3368, coreArithmeticDef_824, on, polynomial_rings_prop_lem_2038⟩ := S.matrix_linear_exists_lem_466 ok (ι := ι) l hj
  refine ⟨o, line hj ▸ matrix_linear_eq_lem_3368, fun N hN => line hj ▸ ?_⟩
  rcases hN with ⟨j', hj', rfl⟩ | off
  · exact line (hj'.trans hj) ▸ polynomial_rings_prop_lem_2038 j' hj'
  obtain ⟨d, injSumDef_2⟩ := S.abs_exists_lem_318 (ι := ι) ok off
  have z := (S.matrix_linear_exists_lem_852 (ι := ι) ok (off.imp (·.1) (·.1))).1
  have h_le_hyp_5400 := ((S.convex_measure_le_lem_3974 ok.pf hj).eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334).convex_measure_prop_lem_1182 
    (prime_eq_zero_lem_4 (Finset.mem_singleton_self (IsCoreArithmeticIffPred60 p m ι l)))
  rw [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330, convex_measure_eq_zero_of_disjoint_lem_2 prime_disjoint_ne_lem.symm z injSumDef_2 h_le_hyp_5400,
    convex_measure_eq_zero_of_disjoint_lem_2 prime_disjoint_ne_lem.symm z injSumDef_2 on, add_zero]

open Classical in
private theorem core_arithmetic_eventually_lem_94 {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) : ∀ᶠ d in atTop, S.IsMatrixLinearExistsPred624 γ lam ι N =
    if N.FG then S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m d) else S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  by_cases fg : N.FG
  · obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 fg
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_left fg, S.matrix_linear_eq_lem_7706 fg,
      inf_eq_left (b := low p m e).2 (hd.trans (Finsupp.supported_mono (Set.Iio_subset_Iio he)))]
  · obtain ⟨d, hd⟩ := eventually_atTop.1 (h.resolve_left fg)
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_right fg, S.matrix_linear_eq_lem_10188 ok fun l hl => hd l (he.trans hl)]

open Classical in
theorem zmod_eq_lem_242 : MatrixLinearNs2544.IsMatrixEqZeroPred8 (fun N : {N : CoreArithmeticNs3798 p m // MatrixLinearNs1468 N} => S.IsMatrixLinearExistsPred624 γ lam ι N.1)
    fun (g : MatrixLinearNs806 p m) N => ⟨matrix_linear_eq_lem_120 g N.1, N.2.matrix_linear_eq_lem_120 g⟩ := by
  intro g _ _ _ _ t a α
  obtain ⟨d, ⟨keep, -⟩, hz⟩ := ((matrix_linear_eventually_lem_176 g).and (eventually_all.2 fun i =>
    (S.core_arithmetic_eventually_lem_94 (ι := ι) ok (a i).2).and (S.core_arithmetic_eventually_lem_94 (ι := ι) ok ((a i).2.matrix_linear_eq_lem_120 g)))).exists
  simp only [fun i => (hz i).1, fun i => (hz i).2, matrix_linear_iff_lem_656]
  have move : ∀ N : CoreArithmeticNs3798 p m, ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom (rho _ ι g)) (W.prop_fld_1460 _ Unit)
      (S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m d)) = S.IsMatrixLinearExistsPred640 γ ι (matrix_linear_eq_lem_120 g N ⊓ low p m d) := fun N => by
    rw [← ConvexMeasureNs210.matrix_linear_eq_lem_120, ← W.convex_measure_eq_lem_14, S.matrix_linear_eq_lem_13440 ok.pf (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right), submodule_eq_lem_176,
      keep]
  exact MatrixLinearNs2544.matrix_linear_prop_lem_2514 _ (W.prop_fld_1460 _) (S.matrix_linear_prop_lem_890 ok m d).1
    (by simpa [keep] using move (low p m d)) (fun _ => move _) (fun _ => move _)
    (fun _ => ⟨S.matrix_linear_prop_lem_1434 ok inf_le_right, S.matrix_linear_prop_lem_1434 ok inf_le_right⟩)
    (fun _ => ⟨S.matrix_linear_prop_lem_1434 ok inf_le_right, S.matrix_linear_prop_lem_1434 ok inf_le_right⟩) _ t α

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
