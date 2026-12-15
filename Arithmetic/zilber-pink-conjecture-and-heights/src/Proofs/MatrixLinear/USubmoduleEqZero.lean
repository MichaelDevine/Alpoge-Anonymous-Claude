import Proofs.MatrixLinear.UConvexMeasure16
import Proofs.MatrixLinear.USum8

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L
variable {m : ℕ} {D G H : PolynomialRingsNs280} {y z : IsPolynomialRingsEqPred490 D.n ℝ} {E : CoreArithmeticNs2402}

theorem submodule_eq_zero_lem_50 : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 z) = ⊥ ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ z) *ᵥ (ψ ∘ z) = 0 := by
  refine Submodule.span_eq_bot.trans ⟨fun h φ ψ => ?_, fun h => ?_⟩
  · have := matrix_linear_iff_lem_1258.1 (submodule_iff_lem_170.2 fun _ => And.right : z ∈ matrixLinearDef_666 (D.submoduleDef_14 z))
    exact h _ ⟨_, this φ, _, this ψ, rfl⟩
  · have a : ∀ x, (∀ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ x *ᵥ (ψ ∘ z) = 0) →
        ∀ v ∈ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z), ad D.L ℚ x *ᵥ v = 0 := fun x b v c =>
      Submodule.span_le (p := LinearMap.ker (ad D.L ℚ x).mulVecLin).2 (Set.range_subset_iff.2 b) c
    have b := fun x c => a x fun ψ => by rw [matrix_eq_lem_1910, a _ (h ψ) x c, neg_zero]
    have c : D.submoduleDef_14 z ≤ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z) :=
      sInf_le ⟨fun x u v w => (b x u v w).symm ▸ zero_mem _, matrix_linear_iff_lem_1258.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩⟩
    rintro _ ⟨x, u, v, w, rfl⟩
    exact b x (c u) v (c w)
theorem core_arithmetic_eq_lem_3960 {n : ℕ} (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ (0 : IsPolynomialRingsEqPred490 n ℝ) = 0 := funext fun _ => φ.map_zero
theorem matrix_linear_eq_zero_of_det_lem {κ : Type} {k : κ → ℕ} {β : ∀ i, Matrix (Fin (k i)) (Fin D.n) ℚ} (hy : y ∈ D.X)
    (h : ∀ x, (∀ i, β i *ᵥ x = 0) → ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0) {v} (a : ∀ i, submoduleMatrixMatrixDef_2 (β i) *ᵥ ad D.L ℝ y *ᵥ v = 0) : ad D.L ℝ y *ᵥ v = 0 := by
  have : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = 0 := matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (U := ⨅ i, LinearMap.ker (β i).mulVecLin)
    (fun x b => h x ((Submodule.mem_iInf _).1 b)) _ (matrix_linear_iff_lem_1258.2 fun φ => (Submodule.mem_iInf _).2 fun i =>
      (matrix_iff_lem_134 φ _ _).symm.trans (by rw [a, core_arithmetic_eq_lem_3960]))
  have b := matrix_linear_eq_lem_10982 hy (x := ad D.L ℝ y *ᵥ v) ⟨v, rfl⟩
  rw [this, mulVec_zero] at b
  exact neg_eq_zero.1 b.symm
theorem matrix_linear_eq_lem_9448 {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {α} (h : MatrixLinearNs2806 L L' α) : MatrixLinearNs2806 L L' (submoduleMatrixMatrixDef_2 α) := h.matrix_det_eq_lem_2 ℝ
theorem matrix_linear_eq_lem_12502 {α z β z'} (a : SchemesCurvesNs922 D G α z) (b : SchemesCurvesNs922 G H β z') : SchemesCurvesNs922 D H (β * α) (submoduleMatrixMatrixDef_2 β *ᵥ z + z') := by
  refine ⟨MatrixLinearNs2806.mul a.lie b.lie, ⟨?_, submodule_eq_zero_lem_50.2 fun φ ψ => ?_⟩, fun y h => ?_, fun x e y h =>
    matrix_linear_eq_zero_of_det_lem (κ := Unit) (β := fun _ => α) h (fun x c => a.ker x (c ()) y h) fun _ => ?_⟩
  · rw [matrix_eq_lem_2850, ← Matrix.mul_assoc, matrix_linear_eq_lem_7480, Matrix.add_mul, b.cen.1, add_zero, ← matrix_linear_eq_lem_9448 b.lie, Matrix.mul_assoc, a.cen.1,
      Matrix.mul_zero]
  · have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad H.L ℚ (ψ ∘ z') *ᵥ β *ᵥ x = 0 := fun ψ x => by
      rw [← submodule_mem_lem_92, ← matrix_eq_lem_1592, mulVec_mulVec, b.cen.1, zero_mulVec, core_arithmetic_eq_lem_3960]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (submoduleMatrixMatrixDef_2 β *ᵥ z + z') = β *ᵥ (ψ ∘ z) + ψ ∘ z' := fun ψ => by
      rw [← matrix_iff_lem_134]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, c, ← MatrixLinearNs2806.matrix_linear_le_of_matrix_lem_2 b.lie, submodule_eq_zero_lem_50.1 a.cen.2, submodule_eq_zero_lem_50.1 b.cen.2, matrix_eq_lem_1910, c]
    simp
  · rw [matrix_eq_lem_2850, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]
    exact b.mem _ (a.mem y h)
  · have := b.ker (α *ᵥ x) (by rwa [mulVec_mulVec]) _ (a.mem y h)
    rwa [← matrix_eq_lem_1592, matrix_linear_eq_lem_7480, add_mulVec, mulVec_mulVec (matrix_linear_prop_of_prime_lem_26 x) (ad G.L ℝ z), a.cen.1, zero_mulVec, add_zero, ← (matrix_linear_eq_lem_9448 a.lie).matrix_linear_le_of_matrix_lem_2] at this
theorem matrix_linear_prop_of_inj_lem_40 (hc : Lie.IsFinrankClosedConvexExistsPred) {α J} (h : MatrixLinearNs2806 D.L G.L α) (i : Function.Injective α.mulVec) (a : J ∈ D.X) (b : submoduleMatrixMatrixDef_2 α *ᵥ J ∈ matrix_linear_nonempty_lem_12 G.L)
    (c : G.y₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 G.L (submoduleMatrixMatrixDef_2 α *ᵥ J)) : SchemesCurvesNs922 D G α 0 := by
  refine ⟨h, ⟨by rw [sum_eq_zero_lem_176, Matrix.zero_mul], submodule_eq_zero_lem_50.2 fun φ ψ => by rw [core_arithmetic_eq_lem_3960 ψ, mulVec_zero]⟩, fun y u => ?_, fun x e y _ => ?_⟩
  · rw [add_zero]
    exact (connectedComponentIn_eq c).le ((matrix_linear_eq_lem_9448 h).matrixLinearDef_510 hc b ((connectedComponentIn_eq a).le u))
  · rw [i (e.trans (mulVec_zero α).symm), show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
theorem matrix_sum_eq_lem_46 {α} (h : MatrixLinearNs2806 G.L D.L α) : D.Sub (LinearMap.range α.mulVecLin) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.matrix_linear_le_of_matrix_lem_2 x y⟩

namespace CoreArithmeticNs3580
variable {F : Fin m → PolynomialRingsNs280} {ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ} {π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ} (d : CoreArithmeticNs3580 D F ι π)
include d
theorem IsConvexMeasureIffPred : ∑ j, submoduleMatrixMatrixDef_2 (ι j) * submoduleMatrixMatrixDef_2 (π j) = 1 := by
  simp only [← matrix_eq_lem_2850]
  exact (matrix_sum_eq_lem_100 _).symm.trans (by rw [d.sum, matrix_eq_lem_1778])
theorem card_abs_prod_le_lem (u : ∀ j, IsPolynomialRingsEqPred490 (F j).n ℝ) (i) : submoduleMatrixMatrixDef_2 (π i) *ᵥ ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ u j = u i :=
  sum_eq_lem_1020 (fun j => ((d.matrix_linear_le_lem_2338 j).matrix_det_eq_lem_2 ℝ).one) (fun i j e => by rw [← matrix_eq_lem_2100, d.matrix_linear_eq_lem_5210 i j e, matrix_sum_eq_zero_lem_10]) u i
theorem convex_measure_mem_lem_12 : y ∈ D.X ↔ ∀ j, submoduleMatrixMatrixDef_2 (π j) *ᵥ y ∈ (F j).X := ⟨fun h j => ((d.matrix_linear_le_lem_2338 j).hom (d.sumDef_200 j)).2 y h, fun h =>
  ((isPreconnected_univ_pi (s := fun j => (F j).X) fun _ => isPreconnected_connectedComponentIn).image
    (fun u => ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ u j) (continuous_finsetSum _ fun j _ =>
      continuous_const.matrix_mulVec (continuous_apply j)).continuousOn).subset_connectedComponentIn
    ⟨_, fun j _ => (d.sumDef_200 j).symm ▸ mem_connectedComponentIn (F j).mem, supp_sum_mem_lem_26 d.IsConvexMeasureIffPred D.y₀⟩ (by
      rintro _ ⟨u, a, rfl⟩
      exact matrix_linear_mem_of_matrix_sum_lem (fun j => (d.matrix_linear_le_lem_2338 j).matrix_det_eq_lem_2 ℝ) d.IsConvexMeasureIffPred fun j =>
        (congrArg (· ∈ matrix_linear_nonempty_lem_12 (F j).L) (d.card_abs_prod_le_lem u j)).mpr (connectedComponentIn_subset _ _ (a j trivial)))
    ⟨_, fun j _ => h j, supp_sum_mem_lem_26 d.IsConvexMeasureIffPred y⟩⟩
theorem core_arithmetic_exists_of_log_surj_lem {B : Fin m → PolynomialRingsNs280} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} {α : ∀ j, Matrix (Fin (F j).n) (Fin (B j).n) ℚ}
    {z : ∀ j, IsPolynomialRingsEqPred490 (F j).n ℝ} (h : ∀ j, G.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0)
    (a : ∀ j, SchemesCurvesNs922 (B j) (F j) (α j) (z j)) : ∃ γ, (∀ j, π j * γ = α j * ρ j) ∧ SchemesCurvesNs922 G D γ (∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ z j) := by
  have g : ∀ i, π i * ∑ j, ι j * (α j * ρ j) = α i * ρ i := fun i => ext_of_mulVec_single fun l => by
    rw [← mulVec_mulVec, sum_mulVec]
    simp only [← mulVec_mulVec _ (ι _)]
    exact sum_eq_lem_1020 (fun j => (d.matrix_linear_le_lem_2338 j).one) d.matrix_linear_eq_lem_5210 _ i
  refine ⟨_, g, ?_⟩
  have e := d.card_abs_prod_le_lem z
  generalize ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ z j = ζ at e
  generalize ∑ j, ι j * (α j * ρ j) = γ at g
  refine ⟨fun x => matrix_linear_exists_of_matrix_sum_lem d.sum fun j => ?_, ⟨matrix_linear_exists_of_matrix_sum_lem d.IsConvexMeasureIffPred fun j => ?_, submodule_eq_zero_lem_50.2 fun φ ψ => matrix_sum_eq_lem_142 d.sum fun j => ?_⟩,
    fun y u => d.convex_measure_mem_lem_12.2 fun j => ?_, fun x u y v => matrix_linear_eq_zero_of_det_lem v (fun x c => k x c y v) fun j => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.matrix_linear_le_lem_2338 j).matrix_linear_iff_of_submodule_lem_24, mulVec_mulVec, Matrix.mul_assoc _ (π j), g]
    exact MatrixLinearNs2806.mul (h j).1 (a j).lie x
  · rw [← Matrix.mul_assoc, matrix_linear_eq_lem_9448 (d.matrix_linear_le_lem_2338 j).matrix_linear_iff_of_submodule_lem_24, e, Matrix.mul_assoc, ← matrix_eq_lem_2850, g, matrix_eq_lem_2850, ← Matrix.mul_assoc, (a j).cen.1,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [(d.matrix_linear_le_lem_2338 j).matrix_linear_iff_of_submodule_lem_24.matrix_linear_le_of_matrix_lem_2, ← matrix_iff_lem_134, ← matrix_iff_lem_134, e, submodule_eq_zero_lem_50.1 (a j).cen.2, mulVec_zero]
  · rw [mulVec_add, e, mulVec_mulVec, ← matrix_eq_lem_2850, g, matrix_eq_lem_2850, ← mulVec_mulVec]
    exact (a j).mem _ ((h j).2 y u)
  · rw [(matrix_linear_eq_lem_9448 (h j).1).matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1592]
    exact (a j).ker _ (by rw [mulVec_mulVec, ← g, ← mulVec_mulVec, u, mulVec_zero]) _ ((h j).2 y v)
theorem sum_eq_lem_32 {U₀} {V : ∀ j, MatrixLinearNs1520 (F j).n} (s : D.Sub U₀) (f : ∀ j, PolynomialRingsNs232 (F j) (V j)) (h : ∀ j, ∀ x ∈ V j, ∃ u ∈ U₀, π j *ᵥ u = x) :
    PolynomialRingsNs232 D U₀ := ⟨s, fun x _ => by
  rw [← supp_sum_mem_lem_26 d.sum x]
  refine sum_mem fun j _ => (Submodule.mem_comap (f := (ι j).mulVecLin) (x := π j *ᵥ x)).1
    (Submodule.span_le.2 ?_ ((f j).2 trivial))
  rintro _ ⟨ω, a, v, b, rfl⟩
  obtain ⟨u, c, rfl⟩ := h j v b
  refine Submodule.subset_span ⟨ι j * ω * π j, fun z => ?_, u, c, by simp [Matrix.mul_assoc]⟩
  rw [Matrix.mul_assoc, (d.matrix_linear_le_lem_2338 j).matrix_linear_iff_of_submodule_lem_24, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.matrix_linear_le_lem_2338 j).polynomial_rings_eq_lem_3548,
    Matrix.mul_assoc (ι j), a, ← Matrix.mul_assoc (ι j)]⟩
theorem pre (cm : Lie.CombinatoricsGraphNs366 E) (h : ∀ j, ∃ p : CoreArithmeticNs228 (F j) E, p.CoreArithmeticNs186) : ∃ p : CoreArithmeticNs228 D E, p.CoreArithmeticNs186 := by
  choose p hp using h
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun a : Σ j, Fin (p j).m => ideal_prime_surj_exists_lem (J' := D.y₀) ((p a.1).P a.2) (d.matrix_linear_le_lem_2338 a.1).logHeightFinrankDef_2
    (by rw [← d.sumDef_200]; exact (((d.matrix_linear_le_lem_2338 a.1).matrix_det_eq_lem_2 ℝ).polynomial_rings_eq_lem_3548 _).symm)
    (fun i e => (((p a.1).P a.2).mem i).1 (by rw [← ((d.matrix_linear_le_lem_2338 a.1).matrix_det_eq_lem_2 ℂ).coreArithmeticDef_34 (((p a.1).P a.2).e i), e, mulVec_zero])) rfl
  let s := (finSigmaFinEquiv (n := fun j => (p j).m)).symm
  have c : ∀ a b : Σ j, Fin (p j).m, a ≠ b →
      ((p a.1).U a.2).map (ι a.1).mulVecLin ≤ D.cen (((p b.1).U b.2).map (ι b.1).mulVecLin) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e _ ⟨u, hu, rfl⟩
    refine matrix_linear_iff_lem_1120.2 ?_
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, (d.matrix_linear_le_lem_2338 j).inc, ← mulVec_mulVec, ← mulVec_mulVec]
    by_cases t : i = j
    · subst t
      rw [(d.matrix_linear_le_lem_2338 i).coreArithmeticDef_34, matrix_linear_iff_lem_1120.1 ((p i).sum.2 a b (fun t => e (t ▸ rfl)) hu) v core_arithmetic_eq_lem_15176, mulVec_zero]
    · rw [mulVec_mulVec u, d.matrix_linear_eq_lem_5210 j i t, zero_mulVec, mulVec_zero, mulVec_zero]
  refine ⟨⟨_, _, _, _, fun k => Q (s k), cm, ⟨?_, fun i j e => c _ _ (s.injective.ne e)⟩, fun k => ?_⟩, fun k => ?_⟩
  · rw [s.iSup_comp (g := fun a => ((p a.1).U a.2).map (ι a.1).mulVecLin), iSup_sigma, eq_top_iff]
    intro x _
    rw [← supp_sum_mem_lem_26 d.sum x]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact (Submodule.map_iSup (ι j).mulVecLin (p j).U).le ⟨_, (p j).sum.1.ge trivial, rfl⟩
  · rw [witt_subspace_eq_lem_336]
    exact ((p _).core_arithmetic_eq_lem_18274 _).imp_left (core_arithmetic_exists_lem_182 _)
  · simp only [witt_subspace_eq_lem_336]
    exact hp _ _
end CoreArithmeticNs3580

theorem card_prod_le_lem_40 : IsArtinGaloisExistsPred568 := fun m F => by
  obtain ⟨D, ι, π, d⟩ := matrix_linear_exists_lem_946 F
  have p := sum_eq_lem_1020 (fun j => (d.matrix_linear_le_lem_2338 j).one) d.matrix_linear_eq_lem_5210
  refine ⟨D, ι, fun j x => ⟨(d.matrix_linear_le_lem_2338 j).logHeightFinrankDef_2 x, fun i e => ?_⟩, ⟨fun x y e => funext fun i => ?_, fun x => ⟨_, supp_sum_mem_lem_26 d.sum x⟩⟩,
    fun y => d.convex_measure_mem_lem_12.trans (by simp only [d.card_abs_prod_le_lem]), fun E => d.pre⟩
  · rw [(d.matrix_linear_le_lem_2338 j).inc, Matrix.mul_assoc, d.matrix_linear_eq_lem_5210 j i e, Matrix.mul_zero]
  · exact (p x i).symm.trans ((congrArg _ e).trans (p y i))
theorem core_arithmetic_le_lem_5026 {B : Fin m → PolynomialRingsNs280} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} (cm : Lie.CombinatoricsGraphNs366 E) (h : ∀ j, G.Hom (B j) (ρ j))
    (s : ∀ j, Function.Surjective (ρ j).mulVec) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0)
    (a : ∀ j, ∃ F α, SchemesCurvesNs922 (B j) F α 0 ∧ PolynomialRingsNs232 F (LinearMap.range α.mulVecLin) ∧ ∃ p : CoreArithmeticNs228 F E, p.CoreArithmeticNs186) :
    ∃ D α, SchemesCurvesNs922 G D α 0 ∧ PolynomialRingsNs232 D (LinearMap.range α.mulVecLin) ∧ ∃ p : CoreArithmeticNs228 D E, p.CoreArithmeticNs186 := by
  choose F α a b c using a
  obtain ⟨D, ι, π, d⟩ := matrix_linear_exists_lem_946 F
  obtain ⟨γ, g, l⟩ := d.core_arithmetic_exists_of_log_surj_lem h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at l
  refine ⟨D, γ, l, d.sum_eq_lem_32 (matrix_sum_eq_lem_46 l.lie) b ?_, d.pre cm c⟩
  rintro j _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := s j x
  exact ⟨_, ⟨u, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g, mulVec_mulVec]⟩
end PureShimura.Top.U
