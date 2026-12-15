module
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRingsMem
public import Proofs.ConvexMeasure.MatrixLinearNs2544MatrixEqPred40
import Proofs.MatrixLinear.MatrixLinearNs1650AbsMem326
import Proofs.MatrixLinear.MatrixLinearNs1650Abs
import Proofs.MatrixLinear.MatrixLinearNs2544MatrixLinearEq

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : ConvexMeasureSitesNs2 p γ lam)
namespace WittSubspaceNs1120
include ok

theorem abs_eq_lem_1126 (g : MatrixLinearNs806 p m) : CoreArithmeticNs488 {y | Cone (S.IsMatrixLinearExistsPred624 γ lam ι '' {N | MatrixLinearNs30 g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, submoduleDef_50, hx, hy, hz⟩ := ((matrix_linear_eventually_lem_112 g).and ((S.matrix_linear_eventually_of_abs_lem ok hx).and
    ((S.matrix_linear_eventually_of_abs_lem ok hy).and (S.matrix_linear_eventually_of_abs_lem ok hz)))).exists
  exact (S.matrix_linear_eq_lem_3120 ok submoduleDef_50).add x hx y hy z hz

theorem core_arithmetic_eq_of_abs_lem_40 (g : MatrixLinearNs806 p m) (y : W.M.F) (h : Cone (S.IsMatrixLinearExistsPred624 γ lam ι '' {N | MatrixLinearNs30 g N}) y) : PolynomialRingsNs74 y :=
  let ⟨_, submoduleDef_50, hy⟩ := ((matrix_linear_eventually_lem_112 g).and (S.matrix_linear_eventually_of_abs_lem ok h)).exists
  S.matrix_linear_eq_lem_4974 ok submoduleDef_50 hy

theorem convex_measure_exists_lem_304 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred624 γ lam ι (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j') ∨ MatrixLinearNs2552 1 l N →
      FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred624 γ lam ι (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  have line : ∀ j' ≤ j, S.IsMatrixLinearExistsPred624 γ lam ι (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j') = S.G γ (m + 1) j' (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) :=
    fun j' h => (S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _)).trans (S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 (h.trans hj))
  obtain ⟨o, matrix_linear_eq_lem_3368, hN, on, polynomial_rings_prop_lem_2038⟩ := S.matrix_linear_exists_lem_466 (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, matrix_linear_eq_lem_3368, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ polynomial_rings_prop_lem_2038 j' h
  · obtain ⟨d, hd⟩ := S.abs_exists_lem_318 (ι := ι) ok off
    have convex_measure_eq_lem_1910 := S.convex_measure_le_lem_3974 ok.pf hj
    have h_le_hyp_5400 := (convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 (ι := ι) (l := l))).convex_measure_prop_lem_1182 (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
    rw [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330, convex_measure_eq_lem_500, convex_measure_eq_zero_of_disjoint_lem_2 prime_disjoint_ne_lem (convex_measure_eq_lem_1910.coreArithmeticDef_824 _ matrix_linear_eq_lem_8334) h_le_hyp_5400 hd, convex_measure_eq_lem_500,
      convex_measure_eq_zero_of_disjoint_lem_2 prime_disjoint_ne_lem hN on hd, add_zero]

open Classical in
private theorem core_arithmetic_eventually_lem_94 {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) : ∀ᶠ d in atTop, S.IsMatrixLinearExistsPred624 γ lam ι N =
    if N.FG then S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m d) else S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := submodule_supp_iff_lem.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.matrix_linear_eq_lem_7706 fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d log_eventually_lem_8
    rw [ite_eq_right cof.matrix_linear_eq_lem_4876, S.matrix_linear_eq_lem_10188 ok log_eventually_lem_8]

theorem zmod_eq_lem_242 : MatrixLinearNs2544.IsMatrixEqZeroPred8 (fun N : {N : CoreArithmeticNs3798 p m // MatrixLinearNs1468 N} => S.IsMatrixLinearExistsPred624 γ lam ι N.1)
    fun (g : MatrixLinearNs806 p m) N => ⟨matrix_linear_eq_lem_120 g N.1, N.2.matrix_linear_eq_lem_120 g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, log_exp_le_of_norm_lem_12⟩ := ((matrix_linear_eventually_lem_176 g).and (eventually_all.2 fun i =>
    (S.core_arithmetic_eventually_lem_94 (ι := ι) ok (a i).2).and (S.core_arithmetic_eventually_lem_94 (ι := ι) ok ((a i).2.matrix_linear_eq_lem_120 g)))).exists
  have move : ∀ N : CoreArithmeticNs3798 p m, rho _ ι g • S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m d) = S.IsMatrixLinearExistsPred640 γ ι (matrix_linear_eq_lem_120 g N ⊓ low p m d) := fun N => by
    rw [S.matrix_linear_eq_lem_13440 ok.pf (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right), submodule_eq_lem_176, fix]
  have top : rho _ ι g • S.IsMatrixLinearExistsPred640 γ ι (low p m d) = S.IsMatrixLinearExistsPred640 γ ι (low p m d) := by rw [S.matrix_linear_eq_lem_13440 ok.pf (matrix_linear_le_lem_1164 d), fix]
  have polynomial_rings_prop_lem_2038 := fun N : CoreArithmeticNs3798 p m => S.matrix_linear_prop_lem_1434 (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (log_exp_le_of_norm_lem_12 i).1, fun i => (log_exp_le_of_norm_lem_12 i).2, matrix_linear_iff_lem_656]
  exact MatrixLinearNs2544.matrix_linear_prop_lem_2514 (W.act.hom (rho _ ι g)) (W.prop_fld_1460 _) (S.matrix_linear_prop_lem_890 ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨polynomial_rings_prop_lem_2038 _, polynomial_rings_prop_lem_2038 _⟩) (fun i => ⟨polynomial_rings_prop_lem_2038 _, polynomial_rings_prop_lem_2038 _⟩) _ t α

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
