module

public import Proofs.MatrixLinear.TopShiftMatrixLinearEq

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
open CoreArithmeticNs3666
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem tensor_liouville_eventually_lem_70 {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K} (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, ConvexMeasureNs1594 (H i) (P i)) : ∃ (B : ConvexMeasureNs826.ConvexMeasureNs1594 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.convex_measure_eq_lem_5202 fun i => ⟨(b i).toConvexMeasureNs1594, (b i).matrixLinearDef_900⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 S
    rw [hB, hB]
    exact U.core_arithmetic_eq_lem_25524 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.matrixLinearDef_900 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

structure TowerConstants (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (Q : MatrixLinearNs2836 O.a) where
  N : ℕ → ConvexMeasureNs826.{0} K
  c : ∀ n, ConvexMeasureNs826.ConvexMeasureNs2184 O.M (N n)
  V' : ∀ n, (N n).F
  mvpolyPolyDerivDef_50 : ∀ n, ConvexMeasureNs826.TensorLiouvilleNs98 (c n) (witt_subspace_eq_lem_40 Q (A p n)) (V' n)
  Ω : ConvexMeasureNs4 K (MatrixLinearNs2728 p)
  U : ConvexMeasureNs826.TensorLiouvilleNs12 (hyperfilter ℕ) N Ω.M
  zmod_eq_lem_226 : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.core_arithmetic_le_of_poly_lem_2 c).matrixLinearDef_1292 ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.core_arithmetic_le_of_poly_lem_2 c).matrixLinearDef_1292 ι S)
  prop_fld_946 : ∀ g (x : ℕ → O.M.F), (FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) fun n => (c n).convexMeasureDef_370 (x n) ⊞₂ V' n) →
    Ω.a.convexMeasureDef_370 g (U.convexMeasureDef_2 fun n => (c n).convexMeasureDef_370 (x n) ⊞₂ V' n) = U.convexMeasureDef_2 fun n => (c n).convexMeasureDef_370 (O.a.convexMeasureDef_370 g (x n)) ⊞₂ V' n

variable {O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} {Q : MatrixLinearNs2836 O.a}
private theorem log_eventually_lem_8 {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem convex_measure_eq_of_tendsto_log_lem (hQ : Q.CoreArithmeticNs2236) : Nonempty (TowerConstants O Q) := by
  choose O' c V' mvpolyPolyDerivDef_50 fix using fun n => convex_measure_exists_lem_358 (O.tensor_liouville_le_lem_2 (artin_galois_exists_of_submodule_lem (A p n)).subtype) (witt_subspace_eq_lem_40 Q (A p n))
    fun g => (matrix_linear_eq_of_zmod_lem_18 hQ g.1 _).trans (congrArg _ (matrix_linear_eq_lem_8888 g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := tensor_liouville_eventually_lem_70 U _ (fun g => log_eventually_lem_8 (matrix_linear_eventually_lem_126 g)) fun n => (O' n).a
  have zmod_eq_lem_226 : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).matrixLinearDef_1292 ι S) = (c n).matrixLinearDef_1292 ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).zmod_eq_lem_226 (π g n) ι S).symm.trans (congrArg (fun γ => (c n).matrixLinearDef_1292 ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toConvexMeasureNs2184
    V' := V'
    mvpolyPolyDerivDef_50 := mvpolyPolyDerivDef_50
    Ω := ⟨Ω, ⟨B.toConvexMeasureNs1594, B.matrixLinearDef_900⟩, (U.core_arithmetic_le_of_poly_lem_2 fun n => (c n).toConvexMeasureNs2184).mass_2.trans O.one⟩
    U := U
    zmod_eq_lem_226 := fun g ι _ S => ((hB g ι _).trans (U.core_arithmetic_eq_lem_25524 ((zmod_eq_lem_226 g).mono fun n hn => hn ι S))).symm
    prop_fld_946 := fun g x hx => ?_ }⟩
  refine (U.tensor_liouville_eq_lem_812 (b := B) (fun n => (O' n).a.matrixLinearDef_900 (π g n)) (hB g Unit) hx).trans ?_
  refine (U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 ((zmod_eq_lem_226 g).mono fun n hn => ?_)
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1150]
  exact congrArg₂ _ (FilteredRingGrading.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace TowerConstants
variable (T : TowerConstants O Q)
def d : ConvexMeasureNs552 O.a T.Ω.a := ⟨T.U.core_arithmetic_le_of_poly_lem_2 T.c, T.zmod_eq_lem_226⟩
def low (φ : PolynomialRingsNs232 p) (n : ℕ) : (T.N n).F := (T.c n).convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : PolynomialRingsNs232 p) : T.Ω.M.F := T.U.convexMeasureDef_2 (T.low φ)

theorem tensor_liouville_eventually_lem_92 (x : O.M.F) : T.d.convexMeasureDef_370 x = T.U.convexMeasureDef_2 fun n => (T.c n).convexMeasureDef_370 x := T.U.tensor_liouville_eq_lem_750 T.c x
private theorem tensor_liouville_eq_zero_lem_72 {x y : ∀ n, (T.N n).F} (hx : FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) x) (hy : FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (x n) (y n) = 0) : tensorLiouvilleDef_126 (T.U.convexMeasureDef_2 x) (T.U.convexMeasureDef_2 y) = 0 :=
  tendsto_nhds_unique ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 hx hy) (tendsto_const_nhds.congr' (log_eventually_lem_8 (h.mono fun _ => .symm)))

variable (hQ : Q.CoreArithmeticNs2236) {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}
include hQ
theorem tensor_liouville_eventually_lem_10 (h : φ u ≠ 0) : ∀ᶠ n in atTop, FilteredRingGrading.ConvexMeasureShiftNs ((T.c n).convexMeasureDef_370 (Q.F u)) (T.low φ n) :=
  (supp_eventually_lem_4 u).mono fun n hn => Top.tensor_liouville_eventually_lem_10 hQ (T.mvpolyPolyDerivDef_50 n) hn h
theorem tensor_liouville_eq_lem_322 (h : φ ≠ 0) : FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .tensor_liouville_prop_lem_118 (log_eventually_lem_8 ((T.tensor_liouville_eventually_lem_10 hQ hu).mono fun n hn => by rw [hn.schemes_curves_eq_lem_2, convex_measure_le_lem_2300]))
theorem matrix_linear_eq_lem_3368 (h : φ u ≠ 0) : FilteredRingGrading.ConvexMeasureShiftNs (T.d.convexMeasureDef_370 (Q.F u)) (T.H φ) := by
  have tensor_liouville_eq_lem_620 := T.tensor_liouville_eq_lem_322 hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [FilteredRingGrading.ConvexMeasureShiftNs, tensor_liouville_eventually_lem_92, H, ← ((T.U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 (ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 T.c _) tensor_liouville_eq_lem_620).2,
    (T.U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 (y := fun _ => FilteredRingGrading.const 0) (log_eventually_lem_8 (T.tensor_liouville_eventually_lem_10 hQ h)),
    ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_6 0).2, FilteredRingGrading.convex_measure_eq_lem_136]
theorem tensor_liouville_eq_zero_lem_12 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (Q.F u)) (T.d.convexMeasureDef_370 (Q.F v)) = 0 ∧ tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (Q.F u)) (T.H ψ) = 0 := by
  have level := ((supp_eventually_lem_4 u).and (supp_eventually_lem_4 v)).mono fun n hn =>
    Top.tensor_liouville_eq_zero_lem_12 hQ (T.mvpolyPolyDerivDef_50 n) hn.1 hn.2 u0 h₀ h₁
  rw [tensor_liouville_eventually_lem_92, tensor_liouville_eventually_lem_92]
  exact ⟨T.tensor_liouville_eq_zero_lem_72 (ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 T.c _) (ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 T.c _) (level.mono fun _ => And.left),
    T.tensor_liouville_eq_zero_lem_72 (ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 T.c _) (T.tensor_liouville_eq_lem_322 hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem tensor_liouville_eq_zero_lem_66 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : tensorLiouvilleDef_126 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.convexMeasureDef_2 fun n => (T.c n).convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((supp_eventually_lem_4 u).and (supp_eventually_lem_4 v)).mono fun n hn =>
    Top.tensor_liouville_eq_zero_lem_66 hQ (T.mvpolyPolyDerivDef_50 n) hn.1 hn.2 hφ h₀ h₁
  have tensor_liouville_eq_lem_620 := T.tensor_liouville_eq_lem_322 hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have h_eq_hyp_1470 := T.tensor_liouville_eq_lem_322 hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.tensor_liouville_eq_zero_lem_72 tensor_liouville_eq_lem_620 h_eq_hyp_1470 (level.mono fun _ => And.left), ((T.U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 tensor_liouville_eq_lem_620 h_eq_hyp_1470).2.symm.trans
    ((T.U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 (log_eventually_lem_8 (level.mono fun _ => And.right)))⟩
theorem tensor_liouville_ne_zero_lem_16 (g : MatrixLinearNs2728 p) (h : φ ≠ 0) : T.Ω.a.convexMeasureDef_370 g (T.H φ) = T.H (IsAbsZmodEqPred2 g φ) := by
  refine (T.prop_fld_946 g _ (T.tensor_liouville_eq_lem_322 hQ h)).trans ((T.U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 (log_eventually_lem_8 ?_))
  filter_upwards [matrix_linear_eventually_lem_126 g] with n hn
  rw [matrix_linear_eq_of_zmod_lem_18 hQ, matrix_linear_eq_lem_388 hn, low]
theorem tensor_liouville_eq_lem_462 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.convexMeasureDef_370 (Q.F u ⊞₂ Q.F v) = T.d.convexMeasureDef_370 (Q.F u) ⊞₂ T.d.convexMeasureDef_370 (Q.F v) :=
  convex_measure_eq_lem_5672 _ ((T.tensor_liouville_eq_zero_lem_12 hQ u0 h₀ h₁).1.trans_le (matrix_linear_le_lem_1130 Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem tensor_liouville_eq_lem_518 : ConvexMeasureNs1212 T.Ω.a (fun v => T.d.convexMeasureDef_370 (Q.F v)) T.H where
  prop_fld_178 g v core_arithmetic_eq_lem_15176 := by rw [← T.d.convex_measure_eq_lem_6662, Q.prop_fld_178 g v core_arithmetic_eq_lem_15176]
  prop_fld_2368 g φ hφ := T.tensor_liouville_ne_zero_lem_16 hQ g hφ.1
  convex_measure_eq_lem_2454 c v hc := by rw [Q.convex_measure_eq_lem_2454 c v hc]
  convex_measure_ne_zero_lem_106 c φ hc := congrArg T.U.convexMeasureDef_2 (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (convex_measure_eq_lem_2596 _ _).trans Q.mean
  matrix_linear_eq_lem_3368 := T.matrix_linear_eq_lem_3368 hQ (by simp)
  prop_fld_870 := (T.tensor_liouville_eq_zero_lem_12 hQ (ψ := IsZmodEventuallyPred p 1) (matrix_linear_ne_zero_lem 0) (by simp) (by simp)).1
  prop_fld_1788 := (T.tensor_liouville_eq_zero_lem_12 hQ (v := e p 1) (matrix_linear_ne_zero_lem 0) (by simp) (by simp)).2
  prop_fld_784 := (T.tensor_liouville_eq_zero_lem_66 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  convex_measure_eq_of_lin_indep_zmod_lem_2 := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h
    rw [← T.tensor_liouville_eq_lem_462 hQ (ψ := IsZmodEventuallyPred p 1 - IsZmodEventuallyPred p 0) ne (by simp) (by simp),
      ← T.tensor_liouville_eq_lem_462 hQ (ψ := IsZmodEventuallyPred p 1) (matrix_linear_ne_zero_lem 0) (by simp) (by simp), Q.convex_measure_eq_of_lin_indep_zmod_lem_2]
  prop_fld_2308 := by
    rw [(T.tensor_liouville_eq_zero_lem_66 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.tensor_liouville_eq_zero_lem_66 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.convexMeasureDef_2 (funext fun n => congrArg (fun B => (T.c n).convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem polynomial_rings_prop_lem_2038 {n n' : O.M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 n n' (Q.F (e p i))) :
    FilteredRingGrading.ConvexMeasureShiftNs (T.d.convexMeasureDef_370 n) (T.d.convexMeasureDef_370 n') ∧ ∀ i, FilteredRingGrading.WittSubspacePointsNs4 (T.d.convexMeasureDef_370 n) (T.d.convexMeasureDef_370 n') (T.H (IsZmodEventuallyPred p i)) := by
  have level := fun i m => matrix_linear_prop_lem_1128 (T.mvpolyPolyDerivDef_50 m) ho (matrix_linear_prop_lem_1918 hQ ho hk _)
    (matrix_linear_eventually_lem_140 (p := p) (Finset.range m) i ▸ matrix_linear_prop_lem_1918 hQ ho hk _)
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (T.d.convexMeasureDef_370 n) (T.d.convexMeasureDef_370 n') := T.U.convex_measure_prop_lem_106 T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨matrix_linear_eq_lem_3368, fun i => (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 ?_⟩
  have tensor_liouville_eq_lem_620 := T.tensor_liouville_eq_lem_322 hQ (convex_measure_eq_lem_5268 i).1
  have lim := ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 tensor_liouville_eq_lem_620 (ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 T.c n)).add
    ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 tensor_liouville_eq_lem_620 (ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 T.c n'))
  rw [tensor_liouville_eventually_lem_92, tensor_liouville_eventually_lem_92]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.polynomial_rings_iff_lem_330 _).1 (level i m).2).symm)
end TowerConstants

theorem convex_measure_prop_lem_1656 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (Q : MatrixLinearNs2836 O.a) (hQ : Q.CoreArithmeticNs2236) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (P : ConvexMeasureNs34 O'.a), (∀ v ≠ 0, P.F v = d.convexMeasureDef_370 (Q.F v)) ∧
      ∀ G : ConvexMeasureNs34 O.a, Q.ConvexMeasureNs1696 G → ∃ G' : ConvexMeasureNs34 O'.a, d.CoreArithmeticNs3616 G G' ∧ ConvexMeasureNs34.ConvexMeasureNs92 G' P := by
  obtain ⟨T⟩ := convex_measure_eq_of_tendsto_log_lem hQ
  refine ⟨T.Ω, T.d, (T.tensor_liouville_eq_lem_518 hQ).convexMeasureDef_638, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨matrix_linear_eq_lem_3368, abs_le_lem_984⟩ := T.polynomial_rings_prop_lem_2038 hQ G.matrix_linear_eq_lem_3368 (abs_eq_lem_670 hG)
  have h_eq_hyp_1754 := fun i => (convex_measure_eq_lem_402 T.d.toConvexMeasureNs2184 matrix_linear_eq_lem_3368 (abs_eq_lem_670 hG i)).1
  exact ⟨G.map T.d matrix_linear_eq_lem_3368, ConvexMeasureNs34.convex_measure_eq_lem_5780 T.d matrix_linear_eq_lem_3368, ConvexMeasureNs34.ConvexMeasureNs92.symm ⟨h_eq_hyp_1754 0, abs_le_lem_984 0, h_eq_hyp_1754 1, abs_le_lem_984 1⟩⟩

end PlacedTensorLiouville.MatrixLinearNs370.Top
