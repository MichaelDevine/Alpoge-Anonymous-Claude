module

public import Proofs.MatrixLinear.TopShiftMatrixLinearEqPart2

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
open CoreArithmeticNs3666
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem tensor_liouville_eventually_lem_70 {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K}
    (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, ConvexMeasureNs1594 (H i) (P i)) : ∃ (B : ConvexMeasureNs826.ConvexMeasureNs1594 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i hi => by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.convex_measure_eq_lem_5202 fun i => (⟨(b i).toConvexMeasureNs1594, (b i).matrixLinearDef_900⟩ : ConvexMeasureNs826.ConvexMeasureNs1594 (H i) (P i))
  refine ⟨⟨⟨fun g => b'.hom (π g), fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => b'.matrixLinearDef_900 (π g)⟩,
    π, hπ, fun g ι _ S => hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A <;>
    simp only [hb']
  · exact U.core_arithmetic_eq_lem_25524 ((hπ 1).mono fun i hi => by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.core_arithmetic_eq_lem_25524 (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi => by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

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
    Ω.a.convexMeasureDef_370 g (U.convexMeasureDef_2 fun n => (c n).convexMeasureDef_370 (x n) ⊞₂ V' n) =
      U.convexMeasureDef_2 fun n => (c n).convexMeasureDef_370 (O.a.convexMeasureDef_370 g (x n)) ⊞₂ V' n

variable {O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} {Q : MatrixLinearNs2836 O.a}
private theorem log_eventually_lem_8 {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem convex_measure_eq_of_tendsto_log_lem (hQ : Q.CoreArithmeticNs2236) : Nonempty (TowerConstants O Q) := by
  let a : ∀ n, ConvexMeasureNs1594 (artin_galois_exists_of_submodule_lem (A p n)) O.M := fun n => O.a.comp (artin_galois_exists_of_submodule_lem (A p n)).subtype
  have fix : ∀ n (g : artin_galois_exists_of_submodule_lem (A p n)), (a n).convexMeasureDef_370 g (witt_subspace_eq_lem_40 Q (A p n)) = witt_subspace_eq_lem_40 Q (A p n) := fun n g => by
    rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, matrix_linear_eq_of_zmod_lem_18 hQ]
    exact congrArg (witt_subspace_eq_lem_40 Q) (matrix_linear_eq_lem_8888 g.2)
  choose N c V' b hc using fun n =>
    ConvexMeasureNs826.tensor_liouville_exists_lem_10 O.M (witt_subspace_eq_lem_40 Q (A p n)) ⟨(a n).toConvexMeasureNs1594, (a n).matrixLinearDef_900⟩ (fix n)
  have mass : ∀ n, (N n).mass_2 = 1 := fun n => (convex_measure_eq_lem_6134 (c n)).trans O.one
  obtain ⟨h_step_hyp_27154, ⟨U⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 (hyperfilter ℕ) N 1 fun n => (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := tensor_liouville_eventually_lem_70 U (fun n => artin_galois_exists_of_submodule_lem (A p n))
    (fun g => log_eventually_lem_8 (matrix_linear_eventually_lem_126 g)) fun n => ⟨(b n).toConvexMeasureNs1594, (b n).matrixLinearDef_900⟩
  have one : h_step_hyp_27154.mass_2 = 1 :=
    tendsto_nhds_unique U.tendsto_eq_lem_452 (tendsto_const_nhds.congr fun n => (mass n).symm)
  let matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ n, ConvexMeasureNs1594 (artin_galois_exists_of_submodule_lem (A p n)) (N n) := fun n => ⟨(b n).toConvexMeasureNs1594, (b n).matrixLinearDef_900⟩
  refine ⟨⟨N, c, V', fun n => (hc n).1, ⟨h_step_hyp_27154, ⟨B.toConvexMeasureNs1594, B.matrixLinearDef_900⟩, one⟩, U, fun g ι _ S => ?_,
    fun g x hx => ?_⟩⟩
  · show U.IsSubmoduleIffPred (fun n => (c n).matrixLinearDef_1292 ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.IsSubmoduleIffPred fun n => (c n).matrixLinearDef_1292 ι S)
    rw [hB]
    exact U.core_arithmetic_eq_lem_25524 ((hπ g).mono fun n hn =>
      (congrArg (fun g' => (c n).matrixLinearDef_1292 ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.tensor_liouville_eq_lem_812 (b := B) (φ := fun n => (b n).hom (π g n)) (fun n => (b n).convex_measure_eq_lem_6806 _)
      (hB g Unit) hx).trans ((U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 ((hπ g).mono fun n hn => ?_))
    have e2 := (congrArg (fun g' => (c n).convexMeasureDef_370 (O.a.convexMeasureDef_370 g' (x n))) hn.symm).trans
      (ConvexMeasureNs552.convex_measure_eq_lem_6662 (a := a n) (b := matrix_det_ne_zero_of_lin_indep_lem_4 n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).convexMeasureDef_370 (π g n) ((c n).convexMeasureDef_370 (x n) ⊞₂ V' n) = _
    rw [ConvexMeasureNs826.ConvexMeasureNs1594.core_arithmetic_eq_lem_24402, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace TowerConstants
variable (T : TowerConstants O Q)
def d : ConvexMeasureNs552 O.a T.Ω.a := ⟨T.U.core_arithmetic_le_of_poly_lem_2 T.c, T.zmod_eq_lem_226⟩
def low (φ : PolynomialRingsNs232 p) (n : ℕ) : (T.N n).F := (T.c n).convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : PolynomialRingsNs232 p) : T.Ω.M.F := T.U.convexMeasureDef_2 (T.low φ)
theorem tensor_liouville_eventually_lem_92 (x : O.M.F) : T.d.convexMeasureDef_370 x = T.U.convexMeasureDef_2 fun n => (T.c n).convexMeasureDef_370 x := T.U.tensor_liouville_eq_lem_750 T.c x
private theorem tensor_liouville_eventually_lem_18 (x : O.M.F) : FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) fun n => (T.c n).convexMeasureDef_370 x :=
  ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 T.c x
private theorem tensor_liouville_eq_zero_lem_72 {x y : ∀ n, (T.N n).F} (hx : FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) x)
    (hy : FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (x n) (y n) = 0) :
    tensorLiouvilleDef_126 (T.U.convexMeasureDef_2 x) (T.U.convexMeasureDef_2 y) = 0 :=
  tendsto_nhds_unique ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 hx hy)
    (tendsto_const_nhds.congr' ((log_eventually_lem_8 h).mono fun _ e => e.symm))
variable (hQ : Q.CoreArithmeticNs2236) {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}
include hQ
theorem tensor_liouville_eventually_lem_10 (h : φ u ≠ 0) : ∀ᶠ n in atTop, FilteredRingGrading.ConvexMeasureShiftNs ((T.c n).convexMeasureDef_370 (Q.F u)) (T.low φ n) :=
  (supp_eventually_lem_4 u).mono fun n hn => Top.tensor_liouville_eventually_lem_10 hQ (T.mvpolyPolyDerivDef_50 n) hn h
theorem tensor_liouville_eq_lem_322 (h : φ ≠ 0) : FilteredRingGrading.TensorLiouvilleNs82 (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .tensor_liouville_prop_lem_118 (μ := (Q.F u).schemes_curves_eq_lem_2.map Neg.neg) (log_eventually_lem_8 ((T.tensor_liouville_eventually_lem_10 hQ hu).mono fun n hn => ?_))
  rw [hn.schemes_curves_eq_lem_2, (T.c n).convex_measure_eq_lem_4110]
theorem matrix_linear_eq_lem_3368 (h : φ u ≠ 0) : FilteredRingGrading.ConvexMeasureShiftNs (T.d.convexMeasureDef_370 (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [FilteredRingGrading.ConvexMeasureShiftNs, T.tensor_liouville_eventually_lem_92, H, ← ((T.U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 (tensor_liouville_eventually_lem_18 T _) (T.tensor_liouville_eq_lem_322 hQ hφ)).2,
    (T.U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 (y := fun _ => FilteredRingGrading.const 0) (log_eventually_lem_8 (T.tensor_liouville_eventually_lem_10 hQ h)),
    ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_6 0).2, FilteredRingGrading.convex_measure_eq_lem_136]
theorem tensor_liouville_eq_zero_lem_12 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (Q.F u)) (T.d.convexMeasureDef_370 (Q.F v)) = 0 ∧ tensorLiouvilleDef_126 (T.d.convexMeasureDef_370 (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((supp_eventually_lem_4 u).and (supp_eventually_lem_4 v)).mono fun n hn =>
    Top.tensor_liouville_eq_zero_lem_12 hQ (T.mvpolyPolyDerivDef_50 n) hn.1 hn.2 u0 h₀ h₁
  simp only [tensor_liouville_eventually_lem_92]
  exact ⟨tensor_liouville_eq_zero_lem_72 T (tensor_liouville_eventually_lem_18 T _) (tensor_liouville_eventually_lem_18 T _) (ev.mono fun _ h => h.1),
    tensor_liouville_eq_zero_lem_72 T (tensor_liouville_eventually_lem_18 T _) (T.tensor_liouville_eq_lem_322 hQ hψ) (ev.mono fun _ h => h.2)⟩
theorem tensor_liouville_eq_zero_lem_66 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    tensorLiouvilleDef_126 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.convexMeasureDef_2 fun n =>
        (T.c n).convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have h_ne_zero_hyp_1210 : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have h_ne_zero_hyp_1904 : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((supp_eventually_lem_4 u).and (supp_eventually_lem_4 v)).mono fun n hn =>
    Top.tensor_liouville_eq_zero_lem_66 hQ (T.mvpolyPolyDerivDef_50 n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨tensor_liouville_eq_zero_lem_72 T (T.tensor_liouville_eq_lem_322 hQ h_ne_zero_hyp_1210) (T.tensor_liouville_eq_lem_322 hQ h_ne_zero_hyp_1904) (ev.mono fun _ h => h.1), ?_⟩
  rw [H, H, ← ((T.U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 (T.tensor_liouville_eq_lem_322 hQ h_ne_zero_hyp_1210) (T.tensor_liouville_eq_lem_322 hQ h_ne_zero_hyp_1904)).2]
  exact (T.U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 (log_eventually_lem_8 (ev.mono fun _ h => h.2))
theorem tensor_liouville_ne_zero_lem_16 (g : MatrixLinearNs2728 p) (h : φ ≠ 0) : T.Ω.a.convexMeasureDef_370 g (T.H φ) = T.H (IsAbsZmodEqPred2 g φ) := by
  refine (T.prop_fld_946 g (fun n => witt_subspace_eq_lem_40 Q (A p n ⊓ LinearMap.ker φ)) (T.tensor_liouville_eq_lem_322 hQ h)).trans ?_
  refine (T.U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 (log_eventually_lem_8 ((matrix_linear_eventually_lem_126 g).mono fun n hn => ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [matrix_linear_eq_of_zmod_lem_18 hQ, matrix_linear_eq_lem_388 hn]
theorem tensor_liouville_eq_lem_462 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.convexMeasureDef_370 (Q.F u ⊞₂ Q.F v) = T.d.convexMeasureDef_370 (Q.F u) ⊞₂ T.d.convexMeasureDef_370 (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ poly_eq_lem_2 v := fun hu => by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with abelianHeightsDef_526 | e
    exacts [u0 (by rw [abelianHeightsDef_526, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).convexMeasureDef_370 (Q.F u ⊞₂ Q.F v) = (T.c n).convexMeasureDef_370 (Q.F u) ⊞₂ (T.c n).convexMeasureDef_370 (Q.F v) := fun n hn => by
    refine FilteredRingGrading.convex_measure_eq_lem_4706 _ _ _ ((T.mvpolyPolyDerivDef_50 n).convex_measure_eq_lem_4656 ?_)
    have mvpoly_poly_ideal_mem_lem_34 : poly_eq_lem_2 u ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.1
    have schemesCurvesDef_666 : poly_eq_lem_2 v ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← matrix_linear_eq_lem_8068 hQ v0, ← matrix_linear_ne_zero_of_zmod_lem_18 hQ out, ← matrix_linear_eq_lem_8068 hQ u0, convex_measure_eq_lem_500,
      finrank_zmod_eq_lem hQ (sup_le mvpoly_poly_ideal_mem_lem_34 schemesCurvesDef_666), convex_measure_eq_lem_500, finrank_zmod_eq_lem hQ mvpoly_poly_ideal_mem_lem_34, convex_measure_eq_lem_500, finrank_zmod_eq_lem hQ schemesCurvesDef_666,
      finrank_zmod_eq_lem_4 out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [tensor_liouville_eventually_lem_92]
  rw [← ((T.U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_670 (tensor_liouville_eventually_lem_18 T _) (tensor_liouville_eventually_lem_18 T _)).2]
  exact (T.U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74
    (log_eventually_lem_8 (((supp_eventually_lem_4 u).and (supp_eventually_lem_4 v)).mono step))
theorem tensor_liouville_eq_lem_518 : ConvexMeasureNs1212 T.Ω.a (fun v => T.d.convexMeasureDef_370 (Q.F v)) T.H where
  prop_fld_178 g v core_arithmetic_eq_lem_15176 := by simp only [← T.d.convex_measure_eq_lem_6662, Q.prop_fld_178 g v core_arithmetic_eq_lem_15176]
  prop_fld_2368 g φ hφ := T.tensor_liouville_ne_zero_lem_16 hQ g hφ.1
  convex_measure_eq_lem_2454 c d hc := by simp only [Q.convex_measure_eq_lem_2454 c d hc]
  convex_measure_ne_zero_lem_106 c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (convex_measure_eq_lem_2596 (d := T.d.toConvexMeasureNs2184) (Q.F (e p 0))).trans Q.mean
  matrix_linear_eq_lem_3368 := T.matrix_linear_eq_lem_3368 hQ (by simp)
  prop_fld_870 := (T.tensor_liouville_eq_zero_lem_12 hQ (ψ := IsZmodEventuallyPred p 1) (matrix_linear_ne_zero_lem 0) (by simp) (by simp)).1
  prop_fld_1788 := (T.tensor_liouville_eq_zero_lem_12 hQ (v := e p 1) (matrix_linear_ne_zero_lem 0) (by simp) (by simp)).2
  prop_fld_784 := (T.tensor_liouville_eq_zero_lem_66 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  convex_measure_eq_of_lin_indep_zmod_lem_2 := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h
    beta_reduce
    rw [← T.tensor_liouville_eq_lem_462 hQ (ψ := IsZmodEventuallyPred p 1 - IsZmodEventuallyPred p 0) ne (by simp) (by simp),
      ← T.tensor_liouville_eq_lem_462 hQ (ψ := IsZmodEventuallyPred p 1) (matrix_linear_ne_zero_lem 0) (by simp) (by simp), Q.convex_measure_eq_of_lin_indep_zmod_lem_2]
  prop_fld_2308 := by
    have k : LinearMap.ker (IsZmodEventuallyPred p 1) ⊓ LinearMap.ker (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) =
        LinearMap.ker (IsZmodEventuallyPred p 1) ⊓ LinearMap.ker (IsZmodEventuallyPred p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, zmod_eq_lem_512]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.tensor_liouville_eq_zero_lem_66 hQ (u := e p 0) (v := e p 1) (φ := IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) (by simp) (by simp)
      (by simp)).2, (T.tensor_liouville_eq_zero_lem_66 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
theorem polynomial_rings_prop_lem_2038 {n n' : O.M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 n n' (Q.F (e p i))) :
    FilteredRingGrading.ConvexMeasureShiftNs (T.d.convexMeasureDef_370 n) (T.d.convexMeasureDef_370 n') ∧
      ∀ i, FilteredRingGrading.WittSubspacePointsNs4 (T.d.convexMeasureDef_370 n) (T.d.convexMeasureDef_370 n') (T.H (IsZmodEventuallyPred p i)) := by
  have h_step_hyp_56986 : ∀ i m, FilteredRingGrading.ConvexMeasureShiftNs ((T.c m).convexMeasureDef_370 n) ((T.c m).convexMeasureDef_370 n') ∧
      FilteredRingGrading.WittSubspacePointsNs4 ((T.c m).convexMeasureDef_370 n) ((T.c m).convexMeasureDef_370 n') (T.low (IsZmodEventuallyPred p i) m) := fun i m =>
    matrix_linear_prop_lem_1128 (T.mvpolyPolyDerivDef_50 m) ho (matrix_linear_prop_lem_1918 hQ ho hk _)
      (by rw [matrix_linear_eventually_lem_140]; exact matrix_linear_prop_lem_1918 hQ ho hk _)
  have o : FilteredRingGrading.ConvexMeasureShiftNs (T.d.convexMeasureDef_370 n) (T.d.convexMeasureDef_370 n') := T.U.convex_measure_prop_lem_106 T.c (.of_forall fun m => (h_step_hyp_56986 0 m).1)
  refine ⟨o, fun i => (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 o _).2 ?_⟩
  have hi : IsZmodEventuallyPred p i ≠ 0 := fun z => by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 (T.tensor_liouville_eq_lem_322 hQ hi) (tensor_liouville_eventually_lem_18 T n)).add
    ((T.U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 (T.tensor_liouville_eq_lem_322 hQ hi) (tensor_liouville_eventually_lem_18 T n'))
  rw [tensor_liouville_eventually_lem_92, tensor_liouville_eventually_lem_92]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((h_step_hyp_56986 i m).1.polynomial_rings_iff_lem_330 _).1 (h_step_hyp_56986 i m).2).symm)

end TowerConstants

theorem convex_measure_prop_lem_1656 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (Q : MatrixLinearNs2836 O.a) (hQ : Q.CoreArithmeticNs2236) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (P : ConvexMeasureNs34 O'.a),
      (∀ v ≠ 0, P.F v = d.convexMeasureDef_370 (Q.F v)) ∧
      ∀ G : ConvexMeasureNs34 O.a, Q.ConvexMeasureNs1696 G →
        ∃ G' : ConvexMeasureNs34 O'.a, d.CoreArithmeticNs3616 G G' ∧ ConvexMeasureNs34.ConvexMeasureNs92 G' P := by
  obtain ⟨T⟩ := convex_measure_eq_of_tendsto_log_lem (O := O) hQ
  refine ⟨T.Ω, T.d, (T.tensor_liouville_eq_lem_518 hQ).convexMeasureDef_638, fun v _ => rfl, fun G hG => ?_⟩
  obtain ⟨o, hk⟩ := T.polynomial_rings_prop_lem_2038 hQ G.matrix_linear_eq_lem_3368 (abs_eq_lem_670 hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, ConvexMeasureNs34.ConvexMeasureNs92.symm
    ⟨(convex_measure_eq_lem_402 (d := T.d.toConvexMeasureNs2184) o (abs_eq_lem_670 hG 0)).1, hk 0,
      (convex_measure_eq_lem_402 (d := T.d.toConvexMeasureNs2184) o (abs_eq_lem_670 hG 1)).1, hk 1⟩⟩
