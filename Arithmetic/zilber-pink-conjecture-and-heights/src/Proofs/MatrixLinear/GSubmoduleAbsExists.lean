import Proofs.MatrixLinear.GMatrixLinearEqPart5
import Proofs.MatrixLinear.GMatrixLinear444

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 matrix_linear_eq_lem_120)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsSubmoduleAbsExistsPred46 (g r : ℕ) (c : ℝ) (N X : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T, IsSubmoduleMatrixAbsLePred c T → OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T → MatrixLinearNs466 𝔥 N →
  ∃ h : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → AbelianHeightsNs14 (g + r) ℤ, (∀ k i j, |h k i j| ≤ X) ∧
    OptimalSubvarieties.core_arithmetic_le_lem 𝔥 = Submodule.span ℂ (Set.range fun k => OptimalSubvarieties.toC (combinatoricsGraphDef_32 (h k)))
def IsSubmoduleAbsExistsPred78 (g : ℕ) (c : ℝ) (X Y : ℕ) : Prop := ∀ (𝔥 𝔫 : Lie g) τ, CombinatoricsGraphNs10 c τ → MatrixLinearNs2372.ArtinGaloisNs1668 𝔥 τ → CoreArithmeticNs236 𝔫 τ → 𝔫 ≤ 𝔥 →
  𝔥 ≤ 𝔫.normalizer → MatrixLinearNs1724 𝔥.toSubmodule X → ∃ N v, MatrixLinearNs80 𝔫 N v ∧ N ≤ Y ∧ ∀ a b, |v a b| ≤ Y
def SubmoduleCardAbsStruct8 (κ : Type) [Fintype κ] (X Y : ℕ) : Prop := ∀ (ι : Type) (A : ι → κ → ℤ), (∀ i k, |A i k| ≤ X) →
  ∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ Y) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}

theorem card_abs_sum_le_lem_2 {κ : Type} [Fintype κ] {f h : κ → ℤ} {X Y : ℕ} (a : ∀ k, |f k| ≤ X) (b : ∀ k, |h k| ≤ Y) :
    |∑ k, f k * h k| ≤ (Fintype.card κ * (X * Y) : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (a k) (b k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
theorem matrix_linear_eq_zero_lem_1492 (core_arithmetic_le_lem_6338 : MatrixLinearNs992) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (n : MatrixLinearNs2372.ArtinGaloisNs1668 𝔩 τ) {y : AbelianHeightsNs14 g ℚ} (hy : y ∈ 𝔩) (h : ∀ Y ∈ 𝔩, (y * Y).trace = 0) : y = 0 :=
  matrix_linear_eq_of_matrix_lem_498 (K := ℝ) (((core_arithmetic_le_lem_6338 g 𝔩 τ n).2.1 (coreArithmeticDef_926 ℝ y) (submodule_matrix_mem_lem_40 (U := 𝔩.toSubmodule) hy) fun Z IsConvexMeasureExistsPred82 => (Submodule.span_le
    (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (coreArithmeticDef_926 ℝ y)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      change (coreArithmeticDef_926 ℝ y * coreArithmeticDef_926 ℝ A).trace = 0
      rw [← matrix_eq_lem_2582, submodule_matrix_mem_lem_2, h A a, Rat.cast_zero]) IsConvexMeasureExistsPred82).trans matrix_eq_zero_lem_274.symm)
theorem submodule_mem_lem_186 {𝔩 : Lie (g + r)} {N : ℕ} (s : MatrixLinearNs1724 𝔩.toSubmodule N) : MatrixLinearNs466 𝔩 N := ⟨1, matrix_linear_eq_lem_12654, s.trans (Submodule.span_mono
  fun A h => And.intro h.1 (h.2.imp fun _ x => And.intro x.1 (x.2.trans (core_arithmetic_eq_lem_23376 A).symm)))⟩
def polynomial_rings_eq_lem_4420 (𝔮 : Lie (g + r)) (h : ∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) : Lie g := matrixLinearDef_438 (fun a => ∃ A ∈ 𝔮, artin_galois_mem_lem_1100 A = a) ⟨0, zero_mem _, rfl⟩
  (by rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact ⟨A + B, add_mem a b, rfl⟩)
  (by rintro c _ ⟨A, a, rfl⟩; exact ⟨c • A, 𝔮.smul_mem c a, rfl⟩) (by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    obtain ⟨_, x⟩ := polynomial_rings_ne_zero_lem_164.1 (h A a)
    obtain ⟨_, y⟩ := polynomial_rings_ne_zero_lem_164.1 (h B b)
    exact ⟨A * B - B * A, matrix_linear_mem_of_submodule_lem_232 a b, by rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_13980 x y, matrix_linear_eq_lem_13980 y x]⟩)
theorem MatrixLinearNs718.matrix_linear_eq_lem_2976 (F : MatrixLinearNs718) {𝔮 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (a : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T) : MatrixLinearNs2372.ConvexMeasureNs1540 (polynomial_rings_eq_lem_4420 𝔮 a.2.1) (tau_2 T) :=
  ⟨a.1.2, by
    rintro _ ⟨A, h, rfl⟩
    obtain ⟨_, x⟩ := polynomial_rings_ne_zero_lem_164.1 (a.2.1 A h)
    exact (F.matrix_linear_exists_lem_154 x).choose_spec.choose_spec.1, (matrix_linear_iff_of_submodule_matrix_lem (U := (polynomial_rings_eq_lem_4420 𝔮 a.2.1).toSubmodule)).1 (matrix_linear_mem_of_submodule_matrix_lem_38.2 fun l =>
      ⟨_, mvpoly_poly_iff_lem_178.1 a.2.2 l, by rw [← F.matrix_linear_eq_lem_10328 a.1]; rfl⟩)⟩
theorem MatrixLinearNs718.matrix_linear_prop_lem_492 (F : MatrixLinearNs718) {𝒯 : Set (Bool → ArtinGaloisNs1088 (g + r))} (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ absDef_574 g r) {b} (hb : ∀ j, b j ∈ absDef_574 g r)
    (cl : b ∈ closure 𝒯) {𝔮 : Lie ((g + g) + (r + r))} (p : ∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) (ad : ∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (IsIdealAbsExistsPred T)) : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (IsIdealAbsExistsPred b) := by
  have c1 : Continuous (mvpoly_poly_eq_lem_12 : (Bool → AbelianHeightsNs14 (g + r) ℂ) → _) :=
    ((continuous_apply false).matrix_fromBlocks continuous_const continuous_const (continuous_apply true)).matrix_reindex _ _
  have co : ContinuousOn (fun (T : Bool → ArtinGaloisNs1088 (g + r)) j => matrixLinearDef_1292 (T j)) {τ | ∀ j, τ j ∈ absDef_574 g r} := continuousOn_pi.2 fun j =>
    F.cont_eq_of_det_lem.comp (continuous_apply j).continuousOn fun _ h => h j
  refine ⟨(F.core_arithmetic_eq_lem_19562 hb).1, p, (F.core_arithmetic_eq_lem_19562 hb).2 ▸ (OptimalSubvarieties.core_arithmetic_le_lem 𝔮).closed_of_finiteDimensional.closure_subset_iff.2 ?_
    (((c1.comp_continuousOn co b hb).mono h).mem_closure_image cl)⟩
  rintro _ ⟨T, hT, rfl⟩
  have := (ad T hT).2.2
  rwa [(F.core_arithmetic_eq_lem_19562 (h T hT)).2] at this

theorem matrix_linear_le_of_card_lem (F : MatrixLinearNs718) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3346 : PolynomialRingsNs1912) {c : ℝ} {N X X₁ X₃ : ℕ} (h1 : IsSubmoduleAbsExistsPred46 g r c N X) (h2 : IsSubmoduleAbsExistsPred78 g c X X₁)
    (h3 : SubmoduleCardAbsStruct8 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) * (X₁ * X) + X₁ * X) X₃) {a β : ArtinGaloisNs1088 (g + r)}
    (ha : a ∈ absDef_574 g r) (artin_galois_iff_lem_86 : IsSubmoduleMatrixAbsLePred c β) (ad : OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ a) β) (sz : MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ a) N) : ∃ 𝔠 : Lie (g + r), 𝔠 ≤ tensorLiouvilleDef_70 ⊥ a ∧
      combinatorics_graph_mem_lem_360 ⊥ a ≤ 𝔠.normalizer ∧ (∀ T, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ a) T → matrixLinearDef_1292 T - matrixLinearDef_1292 β ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔠) ∧
      MatrixLinearNs1724 𝔠.toSubmodule (Fintype.card (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) * (X₃ * X)) := by
  obtain ⟨h, hb, e⟩ := h1 _ β artin_galois_iff_lem_86 ad sz
  have hq : ∀ k, combinatoricsGraphDef_32 (h k) ∈ combinatorics_graph_mem_lem_360 ⊥ a := fun k => matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℂ) (U := (combinatorics_graph_mem_lem_360 ⊥ a).toSubmodule)
    (e.ge (Submodule.subset_span ⟨k, rfl⟩))
  have hx : ∀ A ∈ combinatorics_graph_mem_lem_360 ⊥ a, ∃ x : _ → ℚ, ∑ k, x k • combinatoricsGraphDef_32 (h k) = A := fun A hA =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℂ) ((Submodule.span_le (p := submoduleMatrixSubmoduleDef ℂ _)).2
      (by rintro _ ⟨k, rfl⟩; exact submodule_matrix_mem_lem_40 (Submodule.subset_span ⟨k, rfl⟩)) (e.le (submodule_le_lem_112 hA))))
  have pb := F.matrix_linear_eq_lem_2976 ad
  obtain ⟨𝔩, le, convexMeasureDef_126, w, nz⟩ := (val_fld_3346 g _ _).1 (matrix_linear_exists_lem_634 pb)
  have h_mem_hyp_3980 : ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ a) T → tau_2 T ∈ MatrixLinearNs2372.submoduleAbsDef 𝔩 (tau_2 β) := fun T k =>
    w ▸ ⟨k.1.2, sub_mem (F.matrix_linear_eq_lem_2976 k).2.2 pb.2.2⟩
  have am := F.matrix_linear_eq_lem_9732 ha submodule_mem_lem_300
  have pm := F.matrix_linear_eq_lem_2976 am
  have lm : 𝔩 ≤ polynomial_rings_eq_lem_4420 _ am.2.1 := (((val_fld_3346 g 𝔩 _).2 convexMeasureDef_126).1 _ (h_mem_hyp_3980 a (F.matrix_linear_mem_lem_1506 ha submodule_mem_lem_300))).2 _ fun Y hY =>
    matrix_linear_mem_lem_1062 ((F.l1 g).1 _ ha.2).1 pm.2.2 hY.2 (matrix_linear_mem_lem_32 (U := 𝔩) (by
      rintro A hA _ ⟨B, b, rfl⟩
      obtain ⟨A, a', rfl⟩ := le hA
      obtain ⟨_, x⟩ := polynomial_rings_ne_zero_lem_164.1 (ad.2.1 A a')
      obtain ⟨_, y⟩ := polynomial_rings_ne_zero_lem_164.1 (am.2.1 B b)
      exact ⟨_, (matrix_linear_iff_lem_1000.1 a').1 B b, by rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_13980 x y, matrix_linear_eq_lem_13980 y x]⟩) Y hY.1 _ pm.2.2)
  obtain ⟨n, v, ⟨n0, pj⟩, n1, vb⟩ := h2 _ 𝔩 _ artin_galois_iff_lem_86.2.1 (matrix_linear_exists_lem_634 pb) convexMeasureDef_126 le nz (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := hx A hA
    rw [show artin_galois_mem_lem_1100 (∑ k, x k • combinatoricsGraphDef_32 (h k)) = ∑ k, x k • combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 (h k)) from map_sum (matrixLinearDef_526 ℚ) _ _]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, hq k, rfl⟩, artin_galois_mem_lem_1100 (h k), fun i j => hb k _ _, rfl⟩))
  have matrix_linear_le_of_matrix_lem_2 : ∀ A ∈ combinatorics_graph_mem_lem_360 ⊥ a, ∀ B ∈ combinatorics_graph_mem_lem_360 ⊥ a, artin_galois_mem_lem_1100 (A * B - B * A) = artin_galois_mem_lem_1100 A * artin_galois_mem_lem_1100 B - artin_galois_mem_lem_1100 B * artin_galois_mem_lem_1100 A := fun A x B y => by
    obtain ⟨_, x⟩ := polynomial_rings_ne_zero_lem_164.1 (ad.2.1 A x)
    obtain ⟨_, y⟩ := polynomial_rings_ne_zero_lem_164.1 (ad.2.1 B y)
    rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_13980 x y, matrix_linear_eq_lem_13980 y x]
  refine ⟨matrixLinearDef_438 (fun A => A ∈ combinatorics_graph_mem_lem_360 ⊥ a ∧ artin_galois_mem_lem_1100 A ∈ 𝔩) ⟨zero_mem _, zero_mem _⟩ (fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩)
    (fun t _ x => ⟨LieSubalgebra.smul_mem _ t x.1, 𝔩.smul_mem t x.2⟩)
    fun A B x y => ⟨matrix_linear_mem_of_submodule_lem_232 x.1 y.1, matrix_linear_le_of_matrix_lem_2 A x.1 B y.1 ▸ matrix_linear_mem_of_submodule_lem_232 x.2 y.2⟩, fun A hA => ?_, fun A x => matrix_linear_iff_lem_1230.2 fun B y =>
      ⟨matrix_linear_mem_of_submodule_lem_232 x y.1, matrix_linear_le_of_matrix_lem_2 A x B y.1 ▸ matrix_linear_iff_lem_1230.1 (nz ⟨A, x, rfl⟩) _ y.2⟩, fun T k => mvpoly_poly_iff_lem_178.2 fun l =>
      ⟨mvpoly_poly_iff_lem_178.1 (sub_mem k.2.2 ad.2.2) l, ?_⟩, fun A hA => ?_⟩
  · obtain ⟨B, b, e⟩ := lm hA.2
    obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322⟩ := F.complex_analytic_eq_of_exp_lem ha
    have u0 : u ∈ tensorLiouvilleDef_70 ⊥ a := le_sup_left (b := subsetEqualIndicator g ⊥) u0
    have d := sub_mem hA.1 (F.artin_galois_le_lem_2424 ha submodule_mem_lem_300 b)
    obtain ⟨t, x⟩ := polynomial_rings_ne_zero_lem_164.1 (ad.2.1 _ d)
    have y : MatrixLinearSpanNs2 0 (A - B + t • u) := by simpa using x.add (u1.smul t)
    have z := matrix_linear_mem_of_submodule_matrix_lem_12 (U := (tensorLiouvilleDef_70 ⊥ a).toSubmodule) (core_arithmetic_mem_of_matrix_lem_40 u0 u1 core_arithmetic_eq_lem_20322 (by simpa using y.coreArithmeticDef_926 (K := ℂ)) (by
      change coreArithmeticDef_926 ℂ (artin_galois_mem_lem_1100 A - artin_galois_mem_lem_1100 B + t • artin_galois_mem_lem_1100 u) = 0
      rw [e, core_arithmetic_eq_lem_20322, sub_self, smul_zero, add_zero, matrix_eq_zero_lem_274]) (by
      rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, ← matrix_eq_lem_770]
      exact submodule_le_lem_112 ((matrix_linear_iff_lem_1000.1 (add_mem d (LieSubalgebra.smul_mem _ t (F.artin_galois_le_lem_2424 ha submodule_mem_lem_300 u0)))).1 u u0)))
    simpa using add_mem (sub_mem (show _ ∈ tensorLiouvilleDef_70 ⊥ a from z) (LieSubalgebra.smul_mem _ t u0)) b
  · have := matrix_linear_mem_of_submodule_matrix_lem_38.1 ((matrix_linear_iff_of_submodule_matrix_lem (U := 𝔩.toSubmodule)).2 (h_mem_hyp_3980 T k).2) l
    rwa [matrix_eq_lem_682, ← F.matrix_linear_eq_lem_10328 k.1, ← F.matrix_linear_eq_lem_10328 ad.1] at this
  obtain ⟨x, rfl⟩ := hx A hA.1
  have lin : ∀ (x : _ → ℚ) (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g), ∑ k, ((matrix_linear_exists_lem_20 v (artin_galois_mem_lem_1100 (h k)) - (n : ℤ) • artin_galois_mem_lem_1100 (h k)) p.1 p.2 : ℤ) * x k =
      (∑ k, x k • combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v (artin_galois_mem_lem_1100 (h k))) - (n : ℚ) • artin_galois_mem_lem_1100 (∑ k, x k • combinatoricsGraphDef_32 (h k))) p.1 p.2 := fun x p => by
    rw [show artin_galois_mem_lem_1100 (∑ k, x k • combinatoricsGraphDef_32 (h k)) = ∑ k, x k • combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 (h k)) from map_sum (matrixLinearDef_526 ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [combinatoricsGraphDef_32, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    push_cast; ring
  have artin_galois_le_lem_818 : ∀ x : _ → ℚ, ∑ k, x k • combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v (artin_galois_mem_lem_1100 (h k))) ∈ 𝔩 := fun x => sum_mem fun k _ => 𝔩.smul_mem _ (pj _).1
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_
    (h3 _ (fun (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) k => (matrix_linear_exists_lem_20 v (artin_galois_mem_lem_1100 (h k)) - (n : ℤ) • artin_galois_mem_lem_1100 (h k)) p.1 p.2) (fun p k => ?_) x fun p => ?_)
  · rintro _ ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, rfl⟩
    refine Submodule.subset_span ⟨⟨sum_mem fun k _ => LieSubalgebra.smul_mem _ _ (hq k), ?_⟩, of fun i j => ∑ k, z k * h k i j,
      fun i j => card_abs_sum_le_lem_2 matrix_linear_mem_lem_1776 fun k => hb k i j, ?_⟩
    · refine (𝔩.toSubmodule.smul_mem_iff (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.2 n0.ne')).1 ?_
      have : ∑ k, (z k : ℚ) • combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v (artin_galois_mem_lem_1100 (h k))) - (n : ℚ) • artin_galois_mem_lem_1100 (∑ k, (z k : ℚ) • combinatoricsGraphDef_32 (h k)) = 0 :=
        Matrix.ext fun i j => (lin _ (i, j)).symm.trans (show _ = (0 : ℚ) by exact_mod_cast matrix_linear_ne_zero_lem_38 (i, j))
      exact sub_eq_zero.1 this ▸ artin_galois_le_lem_818 _
    · ext i j
      simp only [Fintype.linearCombination_apply, Matrix.sum_apply, combinatoricsGraphDef_32, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast; rfl
  · rw [Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add (card_abs_sum_le_lem_2 (fun q => vb _ q) fun q => hb k _ _) ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast n1) (hb k _ _) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [lin, matrix_linear_eq_zero_lem_1492 core_arithmetic_le_lem_6338 convexMeasureDef_126.1 (sub_mem (artin_galois_le_lem_818 x) (𝔩.smul_mem _ hA.2)) fun Y hY => ?_]
    · rfl
    rw [show artin_galois_mem_lem_1100 (∑ k, x k • combinatoricsGraphDef_32 (h k)) = ∑ k, x k • combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 (h k)) from map_sum (matrixLinearDef_526 ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, ← smul_sub, ← neg_sub, smul_mul_assoc, neg_mul, trace_smul, trace_neg, (pj _).2 Y hY, neg_zero, smul_zero]

theorem submodule_mem_lem_132 {A : Type} [Ring A] [Algebra ℚ A] {s t : Set A} {V : Submodule ℚ A} (h : ∀ y ∈ s, ∀ u ∈ t, y * u - u * y ∈ V) :
    ∀ y ∈ Submodule.span ℚ s, ∀ u ∈ Submodule.span ℚ t, y * u - u * y ∈ V := fun y hy u hu =>
  (Submodule.span_le (p := V.comap (LinearMap.mulRight ℚ u - LinearMap.mulLeft ℚ u))).2 (fun y hy =>
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y))).2 (h y hy) hu) hy
theorem submodule_matrix_card_le_lem {n : Type} [Fintype n] [DecidableEq n] {S W : Submodule ℚ (Matrix n n ℚ)} {X : ℕ} (hS : MatrixLinearNs1724 S X) (hW : MatrixLinearNs1724 W X) :
    ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      (∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V) ∧
      MatrixLinearNs1724 U ((2 * Fintype.card n * X + 1) ^ Fintype.card n ^ 2 * X) := by
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ : ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      ∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V :=
    ⟨sInf {V | W ≤ V ∧ ∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V}, le_sInf fun _ h => h.1, fun y hy u hu =>
      Submodule.mem_sInf.2 fun V h => h.2 y hy u (Submodule.mem_sInf.1 hu V h), fun V a b => sInf_le ⟨a, b⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, ∀ j, β j = (2 * Fintype.card n * X + 1) ^ j * X := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℕ → Submodule ℚ (Matrix n n ℚ), ∀ j, Z j = Submodule.span ℚ {A ∈ U | ∃ B : Matrix n n ℤ,
    (∀ i k, |B i k| ≤ β j) ∧ B.map (Int.cast : ℤ → ℚ) = A} := ⟨_, fun _ => rfl⟩
  have mono : Monotone Z := fun i j h => by
    have : β i ≤ β j := by rw [hβ, hβ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)
    rw [IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, B, b, e⟩
    exact ⟨a, B, fun p q => (b p q).trans (Int.ofNat_le.2 this), e⟩
  have st : ∀ j, ∀ y ∈ S, ∀ u ∈ Z j, y * u - u * y ∈ Z (j + 1) := fun j y hy u hu => by
    have : Fintype.card n * (X * β j) + Fintype.card n * (β j * X) ≤ β (j + 1) := by
      rw [hβ (j + 1), pow_succ, mul_right_comm, ← hβ]; nlinarith
    rw [IsConvexMeasureExistsPred82] at hu ⊢
    refine submodule_mem_lem_132 ?_ y (hS hy) u hu
    rintro _ ⟨a, A, a', rfl⟩ _ ⟨b, B, b', rfl⟩
    refine Submodule.subset_span ⟨core_arithmetic_eq_lem_20322 _ a _ b, A * B - B * A, fun p q => (abs_sub _ _).trans ((add_le_add
      (card_abs_sum_le_lem_2 (fun t => a' p t) fun t => b' t q) (card_abs_sum_le_lem_2 (fun t => b' p t) fun t => a' t q)).trans (by exact_mod_cast this)), ?_⟩
    ext p q; simp [Matrix.mul_apply]
  have polynomial_rings_lt_lem_158 : W ≤ Z 0 := hW.trans (by
    rw [IsConvexMeasureExistsPred82, hβ, pow_zero, one_mul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b⟩
    exact ⟨u1 a, b⟩)
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ : ∃ j ≤ Fintype.card n ^ 2, Z (j + 1) ≤ Z j := by
    by_contra! c
    have : ∀ j ≤ Fintype.card n ^ 2 + 1, j ≤ Module.finrank ℚ (Z j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun h => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mono j.le_succ) (c j (by omega))))
    have := (this _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
    omega
  refine ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ?_⟩
  rw [MatrixLinearNs1724, ← hβ, ← IsConvexMeasureExistsPred82]
  exact (wittMvpolyPolyDef_84 (Z j) (polynomial_rings_lt_lem_158.trans (mono j.zero_le)) fun y hy u hu => core_arithmetic_eq_lem_9840 (st j y hy u hu)).trans (mono mvpolyPolyDef_950)

def IsMvpolyPolyCardExistsPred10 (G X X₃ : ℕ) : ℕ := (2 * Fintype.card (artinGaloisDef_1040 G) * (2 * (X₃ * X)) + 1) ^ Fintype.card (artinGaloisDef_1040 G) ^ 2 * (2 * (X₃ * X))
section
variable (F : MatrixLinearNs718) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3346 : PolynomialRingsNs1912) {c : ℝ} {Y X X₁ X₃ : ℕ} (red : ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ))
  (h1 : IsSubmoduleAbsExistsPred46 (g + g) (r + r) c Y X) (h2 : IsSubmoduleAbsExistsPred78 (g + g) c X X₁) (h3 : SubmoduleCardAbsStruct8 (artinGaloisDef_1040 ((g + g) + (r + r)) × artinGaloisDef_1040 ((g + g) + (r + r)))
    (Fintype.card (artinGaloisDef_1040 (g + g) × artinGaloisDef_1040 (g + g)) * (X₁ * X) + X₁ * X) X₃)
include F core_arithmetic_le_lem_6338 val_fld_3346 h1 h2 h3
theorem submodule_card_exists_lem {b : ArtinGaloisNs1088 (g + r)} (artin_galois_iff_lem_86 : IsSubmoduleMatrixAbsLePred c b) {a : Bool → ArtinGaloisNs1088 (g + r)} (ha : ∀ j, a j ∈ absDef_574 g r) (sz : MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) Y)
    (ad : OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred fun _ => b)) {𝔞 : Lie (g + r)} (sum_le_lem_288 : OptimalSubvarieties.ArtinGaloisNs1668 𝔞 (a true))
    (x1 : matrixLinearDef_1292 (a true) - matrixLinearDef_1292 (a false) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞) : ∃ 𝔫, IsSubmoduleCardProdLePred (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) 1 𝔫 ∧ MatrixLinearNs1724 𝔫.toSubmodule
      (IsMvpolyPolyCardExistsPred10 (g + r) X (Fintype.card (artinGaloisDef_1040 ((g + g) + (r + r)) × artinGaloisDef_1040 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  have matrix_eq_lem_2602 := F.core_arithmetic_eq_lem_19562 ha
  obtain ⟨𝔠, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_le_of_card_lem F core_arithmetic_le_lem_6338 val_fld_3346 h1 h2 h3 matrix_eq_lem_2602.1 (((F.val_fld_146 g r g r).1 b b).2.1 c artin_galois_iff_lem_86 artin_galois_iff_lem_86) ad sz
  rw [← mul_assoc] at combinatoricsGraphDef_634
  generalize Fintype.card (artinGaloisDef_1040 ((g + g) + (r + r)) × artinGaloisDef_1040 ((g + g) + (r + r))) * X₃ = Z at combinatoricsGraphDef_634 ⊢
  have cf : 𝔠 ≤ convex_measure_eq_lem_120 1 𝔞 := c1.trans (sup_le (F.matrix_linear_le_lem_1848 matrix_eq_lem_2602.1 (matrix_eq_lem_2602.2 ▸ matrix_linear_iff_lem_32.2 ⟨submodule_le_lem_38 ((F.matrix_linear_iff_lem_1104 sum_le_lem_288.1 sum_le_lem_288.2.1).1 sum_le_lem_288)
    (F.matrix_linear_eq_lem_13516 sum_le_lem_288.1).2.2, by rwa [core_arithmetic_eq_lem_23376]⟩)) (submodule_le_lem_46 _))
  have core_arithmetic_ne_zero_lem_632 : ∀ A ∈ 𝔠, ∃ t, MatrixLinearSpanNs2 t A := fun A h => polynomial_rings_ne_zero_lem_164.1 ((F.matrix_linear_eq_lem_9732 matrix_eq_lem_2602.1 submodule_mem_lem_300).2.1 A (c1 h))
  have sp : ∀ (φ : AbelianHeightsNs14 ((g + g) + (r + r)) ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ) (V : Submodule ℚ _), 𝔠.toSubmodule.map φ ≤ V →
      (∀ B : AbelianHeightsNs14 _ ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : AbelianHeightsNs14 _ ℤ, (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ combinatoricsGraphDef_32 B' = φ (combinatoricsGraphDef_32 B)) →
      𝔠.toSubmodule.map φ ≤ Submodule.span ℚ {A ∈ V | ∃ B : AbelianHeightsNs14 _ ℤ, (∀ i j, |B i j| ≤ (2 * (Z * X) : ℕ)) ∧
        B.map (Int.cast : ℤ → ℚ) = A} := fun φ V v h => Submodule.map_le_iff_le_comap.2 (combinatoricsGraphDef_634.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, B, y, rfl⟩
    exact Submodule.subset_span ⟨v ⟨_, x, rfl⟩, h B y⟩)))
  have one : ∀ s, ∀ B : AbelianHeightsNs14 ((g + g) + (r + r)) ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : AbelianHeightsNs14 (g + r) ℤ,
      (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ combinatoricsGraphDef_32 B' = matrixLinearDef_456 s s (combinatoricsGraphDef_32 B) := fun s B h =>
    ⟨artin_galois_le_lem_2234 s s B, fun i j => (h _ _).trans (Int.ofNat_le.2 (by omega)), rfl⟩
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := submodule_matrix_card_le_lem (S := 𝔠.toSubmodule.map (matrixLinearDef_456 true true) ⊔ 𝔠.toSubmodule.map (matrixLinearDef_456 false false))
    (W := 𝔠.toSubmodule.map (matrixLinearDef_456 true true - matrixLinearDef_456 false false)) (X := 2 * (Z * X))
    (sup_le (sp _ _ le_sup_left (one true)) (sp _ _ le_sup_right (one false))) (sp _ _ le_rfl fun B h =>
      ⟨artin_galois_le_lem_2234 true true B - artin_galois_le_lem_2234 false false B, fun i j => (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by
        push_cast; ring)), by ext i j; exact Int.cast_sub _ _⟩)
  have coreArithmeticDef_2286 : ∀ s, ∀ A ∈ 𝔠, artin_galois_le_lem_2234 s s A ∈ 𝔠.toSubmodule.map (matrixLinearDef_456 true true) ⊔ 𝔠.toSubmodule.map (matrixLinearDef_456 false false) := by
    rintro (_ | _) A h
    exacts [Submodule.mem_sup_right ⟨A, h, rfl⟩, Submodule.mem_sup_left ⟨A, h, rfl⟩]
  have low : ∀ V : Submodule ℚ (AbelianHeightsNs14 (g + r) ℚ), (∀ A ∈ 𝔠, artin_galois_le_lem_2234 true true A - artin_galois_le_lem_2234 false false A ∈ V) →
      (∀ s, ∀ A ∈ 𝔠, ∀ u ∈ V, artin_galois_le_lem_2234 s s A * u - u * artin_galois_le_lem_2234 s s A ∈ V) → U ≤ V := fun V p q => wittMvpolyPolyDef_84 V
    (by rintro _ ⟨A, h, rfl⟩; exact p A h) fun y hy u hu => by
      obtain ⟨_, ⟨A, x, rfl⟩, _, ⟨B, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_mul, mul_add, add_sub_add_comm]
      exact add_mem (q true A x u hu) (q false B z u hu)
  let 𝔑 : Lie (g + r) := matrixLinearDef_438 (fun x => ∀ u ∈ U, x * u - u * x ∈ U) (by simp)
    (fun x y p q u h => by rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem (p u h) (q u h))
    (fun t x p u h => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact U.smul_mem t (p u h))
    fun x y p q u h => by convert sub_mem (p _ (q u h)) (q _ (p u h)) using 1; noncomm_ring
  have convexMeasureDef_132 : ∀ s, ∀ A ∈ 𝔠, artin_galois_le_lem_2234 s s A ∈ 𝔑 := fun s A h => core_arithmetic_eq_lem_20322 _ (coreArithmeticDef_2286 s A h)
  have h_submodule_le_hyp : U ≤ 𝔑.toSubmodule := low _ (fun A h => sub_mem (convexMeasureDef_132 _ A h) (convexMeasureDef_132 _ A h)) fun s A h u hu => matrix_linear_mem_of_submodule_lem_232 (convexMeasureDef_132 s A h) hu
  have IsMvpolyPolyEqPred8 : U ≤ (matrixLinearDef_10 𝔞).toSubmodule := low _ (fun A h => ⟨by simpa only [core_arithmetic_eq_lem_23376] using (cf h).2.2.2, by
      obtain ⟨t, x⟩ := core_arithmetic_ne_zero_lem_632 A h
      simpa using (x.artin_galois_le_lem_2234 true).core_arithmetic_prop_lem_12 (x.artin_galois_le_lem_2234 false)⟩) fun s A h u hu => ⟨matrix_linear_iff_lem_1230.1 (by
      cases s
      · simpa only [core_arithmetic_eq_lem_23376, sub_sub_cancel] using sub_mem (cf h).2.2.1 (𝔞.le_normalizer (cf h).2.2.2)
      · exact (cf h).2.2.1) u hu.1, ((core_arithmetic_ne_zero_lem_632 A h).choose_spec.artin_galois_le_lem_2234 s).matrix_linear_le_of_matrix_lem_2 hu.2⟩
  refine ⟨matrixLinearDef_438 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun t _ => U.smul_mem t) fun x y p q => h_submodule_le_hyp p y q,
    ⟨fun A h => (IsMvpolyPolyEqPred8 h).2, fun T h k => ?_⟩, u4, fun A h => (IsMvpolyPolyEqPred8 h).1⟩
  have coreArithmeticDef_2492 := F.core_arithmetic_eq_lem_19562 (T := fun _ => b) fun _ => artin_galois_iff_lem_86.1
  have d : ∀ l : ℂ →ₗ[ℚ] ℚ, ∃ A ∈ 𝔠, ∀ s, artin_galois_le_lem_2234 s s A = (matrixLinearDef_1292 (T s)).map l - (matrixLinearDef_1292 b).map l := fun l =>
    ⟨_, mvpoly_poly_iff_lem_178.1 (matrix_linear_eq_lem_12938 _ k) l, fun s => by
      rw [(F.core_arithmetic_eq_lem_19562 h).2, coreArithmeticDef_2492.2, matrix_eq_lem_2644, matrix_linear_eq_lem_3138 _ (map_zero l), matrix_linear_eq_lem_3138 _ (map_zero l), matrix_linear_eq_lem_5876, matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220, if_pos rfl, if_pos rfl]⟩
  refine ⟨mvpoly_poly_iff_lem_178.2 fun l => matrix_linear_iff_lem_1230.2 ?_, mvpoly_poly_iff_lem_178.2 fun l => ?_⟩
  · obtain ⟨A, x, e⟩ := d l
    have j := matrix_linear_iff_lem_1230.1 (c2 (mvpoly_poly_iff_lem_178.1 ad.2.2 l))
    rw [coreArithmeticDef_2492.2, matrix_linear_eq_lem_3138 _ (map_zero l)] at j
    generalize (matrixLinearDef_1292 b).map l = y at e j
    have matrix_linear_eq_lem_8048 : ∀ s, ∀ A, artin_galois_le_lem_2234 s s (mvpoly_poly_eq_lem_12 (fun _ => y) * A - A * mvpoly_poly_eq_lem_12 fun _ => y) = y * artin_galois_le_lem_2234 s s A - artin_galois_le_lem_2234 s s A * y := fun s A => by
      rw [matrix_linear_eq_lem_5876, matrix_linear_lt_lem_386, matrix_linear_lt_lem_326]
    have : y ∈ 𝔑 := fun u hu => (low (U ⊓ U.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y)) (fun A h =>
      ⟨u1 ⟨A, h, rfl⟩, by
        have : artin_galois_le_lem_2234 true true _ - artin_galois_le_lem_2234 false false _ ∈ U := u1 ⟨_, j A h, rfl⟩
        rw [matrix_linear_eq_lem_8048, matrix_linear_eq_lem_8048] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) (fun s A h u hu => ⟨convexMeasureDef_132 s A h u hu.1, by
        have := add_mem (convexMeasureDef_132 s _ (j A h) u hu.1) (convexMeasureDef_132 s A h (y * u - u * y) hu.2)
        rw [matrix_linear_eq_lem_8048] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) hu).2
    have z := add_mem (convexMeasureDef_132 true A x) this
    rwa [e, sub_add_cancel] at z
  · obtain ⟨A, x, e⟩ := d l
    have : artin_galois_le_lem_2234 true true A - artin_galois_le_lem_2234 false false A ∈ U := u1 ⟨A, x, rfl⟩
    rwa [e, e, sub_sub_sub_cancel_right, ← matrix_eq_lem_2644, ← core_arithmetic_eq_lem_23376 (matrixLinearDef_1292 (T false))] at this
include red
theorem card_exists_lem_52 {κ : IsMultiplicativeSpectrumPoint (g + r)} (hκ : MatrixLinearNs1276 κ) {b : ArtinGaloisNs1088 (g + r)} (hb : b ∈ absDef_574 g r) {a : Bool → ArtinGaloisNs1088 (g + r)}
    (ha : ∀ j, a j ∈ absDef_574 g r) (sz : MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) Y) (ad : OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred fun j => cond j (arithmeticAction κ.1 b) b))
    {𝔞 : Lie (g + r)} (sum_le_lem_288 : OptimalSubvarieties.ArtinGaloisNs1668 𝔞 (a true)) (x1 : matrixLinearDef_1292 (a true) - complexAnalyticDef_136 ℂ κ (matrixLinearDef_1292 (a false)) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞) :
    ∃ 𝔫, IsSubmoduleCardProdLePred (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) κ 𝔫 ∧ MatrixLinearNs466 𝔫
      (IsMvpolyPolyCardExistsPred10 (g + r) X (Fintype.card (artinGaloisDef_1040 ((g + g) + (r + r)) × artinGaloisDef_1040 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  obtain ⟨γ, hγ, artin_galois_iff_lem_86⟩ := (F.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c red _ (F.matrix_linear_mem_lem_830 hb hκ).1
  have hβ : ∀ j : Bool, MatrixLinearNs1276 (cond j γ (γ * κ)) := by rintro (_ | _); exacts [matrix_linear_eq_lem_10010 hγ hκ, hγ]
  obtain ⟨δ, d1, -, -, core_arithmetic_le_lem_3474⟩ := F.matrixDef_316 hβ
  have q := F.matrix_linear_eq_lem_13846 (𝔲 := ⊥) (F.core_arithmetic_eq_lem_19562 ha).1 d1
  have artin_galois_eq_lem_1714 := F.mvpoly_poly_eq_lem_4 d1 q
  rw [core_arithmetic_le_lem_3474 a ha] at artin_galois_eq_lem_1714
  obtain ⟨h_step_hyp_23402, matrix_deriv_coeff_eq_lem⟩ := matrix_linear_exists_lem_996 γ 𝔞
  have polynomial_rings_prop_lem_664 : ∀ T : Bool → ArtinGaloisNs1088 (g + r), (∀ j, T j ∈ absDef_574 g r) → matrixLinearDef_1292 (arithmeticAction γ.1 (T true)) - matrixLinearDef_1292 (arithmeticAction (γ * κ).1 (T false)) =
      complexAnalyticDef_136 ℂ γ (matrixLinearDef_1292 (T true) - complexAnalyticDef_136 ℂ κ (matrixLinearDef_1292 (T false))) := fun T h => by
    rw [(F.matrix_linear_mem_lem_830 (h true) hγ).2, (F.matrix_linear_mem_lem_830 (h false) (matrix_linear_eq_lem_10010 hγ hκ)).2, core_arithmetic_eq_lem_14810, ← core_arithmetic_eq_lem_6512]
  obtain ⟨h_step_hyp_35684, ⟨p0, submoduleDef_162⟩, s, le⟩ := submodule_card_exists_lem F core_arithmetic_le_lem_6338 val_fld_3346 h1 h2 h3 artin_galois_iff_lem_86 (a := matrix_linear_eq_lem_120 (fun j => cond j γ (γ * κ)) a)
    (fun j => (F.matrix_linear_mem_lem_830 (ha j) (hβ j)).1) (artin_galois_eq_lem_1714.1 Y sz) (by
      have := (artin_galois_eq_lem_1714.2 _).2 ad
      rw [core_arithmetic_le_lem_3474 _ (by rintro (_ | _); exacts [hb, (F.matrix_linear_mem_lem_830 hb hκ).1])] at this
      convert this using 2
      ext1 j
      cases j
      exacts [(F.matrix_linear_eq_lem_5850 hb hγ hκ).symm, rfl]) (((F.mvpoly_poly_eq_lem_4 hγ matrix_deriv_coeff_eq_lem).2 _).1 sum_le_lem_288) (by
      have := (matrix_linear_iff_lem_180 matrix_deriv_coeff_eq_lem _).1 x1
      rw [← polynomial_rings_prop_lem_664 a ha] at this
      exact this)
  obtain ⟨𝔫, cn⟩ := matrix_linear_exists_lem_996 γ⁻¹ h_step_hyp_35684
  have h_cont_hyp_104 := core_arithmetic_eq_lem_9248 (matrix_eq_lem_866 cn) (inv_inv γ).symm
  refine ⟨𝔫, ⟨fun A h => ?_, fun T h k => ?_⟩, (F.mvpoly_poly_eq_lem_4 (matrix_linear_eq_lem_3084 hγ) cn).1 _ (submodule_mem_lem_186 s),
    fun A h => (matrix_linear_iff_lem_1280 matrix_deriv_coeff_eq_lem A).2 (le ((matrix_linear_iff_lem_1280 h_cont_hyp_104 A).1 h))⟩
  · have := (p0 _ ((matrix_linear_iff_lem_1280 h_cont_hyp_104 A).1 h)).MatrixLinearNs2008 (matrix_linear_eq_lem_3084 hγ)
    rwa [← core_arithmetic_eq_lem_6512, inv_mul_cancel, core_arithmetic_eq_lem_23376] at this
  have m' := fun j => (F.matrix_linear_mem_lem_830 (h j) (hβ j)).1
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := submoduleDef_162 (matrix_linear_eq_lem_120 (fun j => cond j γ (γ * κ)) T) m' (by rw [← core_arithmetic_le_lem_3474 T h]; exact (artin_galois_eq_lem_1714.2 _).2 k)
  rw [core_arithmetic_eq_lem_23376] at y2
  refine ⟨?_, (matrix_linear_iff_lem_180 h_cont_hyp_104 _).2 (by rw [← polynomial_rings_prop_lem_664 T h]; exact y2)⟩
  have := ((F.mvpoly_poly_eq_lem_4 (matrix_linear_eq_lem_3084 hγ) cn).2 _).1 ((F.matrix_linear_iff_lem_1104 (m' true) fun A h => polynomial_rings_ne_zero_lem_164.2 ⟨0, p0 A h⟩).2 (F.matrix_linear_le_lem_1848 (m' true) core_arithmetic_le_lem_1694))
  replace this : OptimalSubvarieties.ArtinGaloisNs1668 𝔫 (T true) := F.matrix_linear_eq_lem_3418 (h true) hγ ▸ this
  exact submodule_le_lem_38 ((F.matrix_linear_iff_lem_1104 this.1 this.2.1).1 this) (F.matrix_linear_eq_lem_13516 this.1).2.2
theorem matrix_linear_prop_lem_1750 (M : ℕ) (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (𝔲 : Sub r) b (κ : IsMultiplicativeSpectrumPoint (g + r)) (N : ℕ) t
    (D : AbelianHeightsStruct12 ρ π 𝒯) (u : PolynomialRingsNs2078 𝔲) (hκ : MatrixLinearNs1276 κ) (hb : b ∈ absDef_574 g r) (cl : (fun j => cond j (arithmeticAction κ.1 b) b) ∈ closure 𝒯) a
    (ha : a ∈ 𝒯) (s1 : MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) N) (s2 : MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) Y) (ad : ∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred T)) s (hs : s ∈ 𝒯)
    (val_lt_lem_128 : ∀ γ, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (ρ true γ * κ * (ρ false γ)⁻¹).1) (combinatorics_graph_mem_lem_360 𝔲 (s false)) (combinatorics_graph_mem_lem_360 𝔲 (s true))) (α : Bool → IsMultiplicativeSpectrumPoint (g + r))
    (hα : ∀ j, MatrixLinearNs1276 (α j)) (st : (α true)⁻¹ * κ * α false ∈ artin_galois_eq_lem_4852 g r M) : CoreArithmeticNs96 (M := M) 𝔲 N
      (IsMvpolyPolyCardExistsPred10 (g + r) X (Fintype.card (artinGaloisDef_1040 ((g + g) + (r + r)) × artinGaloisDef_1040 ((g + g) + (r + r))) * X₃))
      (arithmeticAction (α false)⁻¹.1 (s false)) (arithmeticAction (α true)⁻¹.1 (s true)) (.inl t) := by
  have m := D.mem s hs
  have le : IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)) ≤ combinatorics_graph_mem_lem_360 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, core_arithmetic_eq_lem_23376] at this
  have x1 := matrix_linear_mem_lem_472 F D u hκ hb cl hs val_lt_lem_128 ha
  have sum_le_lem_288 := matrix_linear_exists_lem_1036 F D u hs a ha
  generalize IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)) = 𝔞 at le x1 sum_le_lem_288
  have matrixLinearDef_510 : ∀ T : Bool → ArtinGaloisNs1088 (g + r), (∀ j, T j ∈ absDef_574 g r) → OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred T) →
      matrixLinearDef_1292 (T true) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞.normalizer ∧ matrixLinearDef_1292 (T true) - complexAnalyticDef_136 ℂ κ (matrixLinearDef_1292 (T false)) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞 := fun T h k => by
    have := F.matrix_linear_prop_of_mvpoly_poly_lem_2 (F.core_arithmetic_eq_lem_19562 (D.mem a ha)).1 k (𝔣 := convex_measure_eq_lem_120 κ 𝔞) (by
      rw [(F.core_arithmetic_eq_lem_19562 (D.mem a ha)).2]
      exact matrix_linear_iff_lem_32.2 ⟨submodule_le_lem_38 ((F.matrix_linear_iff_lem_1104 sum_le_lem_288.1 sum_le_lem_288.2.1).1 sum_le_lem_288) (F.matrix_linear_eq_lem_13516 sum_le_lem_288.1).2.2, x1⟩)
    rw [(F.core_arithmetic_eq_lem_19562 h).2] at this
    exact matrix_linear_iff_lem_32.1 this
  obtain ⟨h_step_hyp_17132, ⟨p0, submoduleDef_162⟩, sz, na'⟩ := card_exists_lem_52 F core_arithmetic_le_lem_6338 val_fld_3346 red h1 h2 h3 hκ hb (D.mem a ha) s2 (F.matrix_linear_prop_lem_492 D.mem
    (by rintro (_ | _); exacts [hb, (F.matrix_linear_mem_lem_830 hb hκ).1]) cl (ad a ha).2.1 ad) sum_le_lem_288 x1
  have hα' := fun j => matrix_linear_eq_lem_3084 (hα j)
  refine ⟨F.matrix_linear_prop_lem_1604 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.finrank_submodule_subset_lem (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have linear_recurrence_eq_lem_486 := (matrixLinearDef_510 (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have linear_recurrence_eq_lem_500 := (matrix_linear_iff_lem_180 ((F.val_fld_2816 g r _ (F.polynomialRingsDef_1072 hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (submodule_le_lem_38 le (sub_mem linear_recurrence_eq_lem_486 (matrixLinearDef_510 s m (ad s hs)).2))
      (submodule_le_lem_38 ((le_sup_right : subsetEqualIndicator g 𝔲 ≤ tensorLiouvilleDef_70 𝔲 _).trans (F.artin_galois_le_lem_2424 (m true) u)) linear_recurrence_eq_lem_500) using 1
    simp only [core_arithmetic_eq_lem_14810, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := matrix_linear_exists_lem_996 (α true)⁻¹ h_step_hyp_17132
    have n1 : OptimalSubvarieties.ArtinGaloisNs1668 h_step_hyp_17132 (s true) := (F.matrix_linear_iff_lem_1104 (m true) fun A h => polynomial_rings_ne_zero_lem_164.2 ⟨0, p0 A h⟩).2
      (F.matrix_linear_le_lem_1848 (m true) (submoduleDef_162 s m (ad s hs)).1)
    have mk := F.matrix_linear_mem_lem_830 (m false) hκ
    refine ⟨𝔫, ((F.mvpoly_poly_eq_lem_4 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.mvpoly_poly_eq_lem_4 (hα' true) c).1 _ sz, fun T hT => ?_,
      _, inv_mem st, _, (F.complex_analytic_eq_lem_108 (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((matrix_linear_iff_lem_1280 (matrix_eq_lem_866 c) A).1 hA)).MatrixLinearNs2008 (hα' true)
      rw [core_arithmetic_eq_lem_15126] at this
      rw [convex_measure_iff_lem_120.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.surj_eq_lem (hα' true) hT.1
      exact (F.complex_analytic_eq_lem_108 (hα' true) (F.tensor_liouville_prop_lem_220 (m true) (hα' true)) (m true) h).1 (F.finrank_submodule_subset_lem (m true) u
        ⟨h, submodule_le_lem_38 (na'.trans le) ((F.complex_analytic_eq_lem_108 (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (submoduleDef_162 s m (ad s hs)).2
    · rw [← F.matrix_linear_eq_lem_5850 (m false) (hα' true) hκ, ← F.matrix_linear_eq_lem_5850 (m false)
        (matrix_linear_eq_lem_3084 (matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (hα' true) hκ) (hα false))) (matrix_linear_eq_lem_10010 (hα' true) hκ)]
      exact congrArg (fun x : IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction x.1 (s false)) (by group)
end
end OptimalSubvarieties.MatrixLinearNs1842.G
