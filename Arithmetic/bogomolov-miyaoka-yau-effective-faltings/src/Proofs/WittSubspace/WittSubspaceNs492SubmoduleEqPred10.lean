import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Proofs.ComplexAnalytic.TorusFourierNs22ComplexAnalyticEq

section

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

def IsSubmoduleEqPred10 (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  DiscreteTopology Λ ∧ Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤

structure WittSubspaceNs772 (Λ : AddSubgroup (Fin g → ℂ))
    (R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop) : Prop where
  ex : ∀ x, ∃ W q, x ∈ W ∧ R W q
  artin_galois_prop_lem_1672 : ∀ W q, R W q → IsOpen W ∧ DifferentiableOn ℂ q W ∧ ∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0
  rel : ∀ W q W' q', R W q → R W' q' → ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c (W ∩ W') ∧
    ∀ z ∈ W ∩ W', q' z = c z • q z
  convex_measure_exists_lem_240 : ∀ l ∈ Λ, ∀ W q, R W q → R ((· + l) ⁻¹' W) fun z => q (z + l)

def matrixDef_234 (H : Matrix (Fin g) (Fin g) ℂ) (z y : Fin g → ℂ) : ℂ := star y ⬝ᵥ H *ᵥ z

structure WittSubspaceStruct252 (Λ : AddSubgroup (Fin g → ℂ)) (R : Set (Fin g → ℂ) →
    ((Fin g → ℂ) → I → ℂ) → Prop)
    (φ : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → (Fin g → ℂ) → ℝ) : Prop where
  cont : ∀ W q, R W q → ContinuousOn (φ W q) W
  rel : ∀ W q W' q', R W q → R W' q' → ∀ l ∈ Λ, ∀ z ∈ W, z + l ∈ W' →
    Real.exp (φ W q z) * ‖q' (z + l)‖ = Real.exp (φ W' q' (z + l)) * ‖q z‖

structure WittSubspaceNs142 (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ)
    (ϑ : (Fin g → ℂ) → I → ℂ) : Prop where
  core_arithmetic_eq_lem_19180 : H.IsHermitian
  diff : Differentiable ℂ ϑ
  convex_measure_exists_lem_240 : ∀ l ∈ Λ, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z,
    ϑ (z + l) = (χ * Complex.exp (Real.pi * (matrixDef_234 H z l + matrixDef_234 H l l / 2))) • ϑ z

def wittSubspaceDef_940 (g : ℕ) : AddSubgroup (MatrixStruct42 (Fin g)) :=
  AddSubgroup.closure (Set.range wittSubspaceDef_170)

def IsWittSubspacePropPred54 (j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782)))
    (σ : RingAut ℂ) (a a' : MatrixStruct42 (Fin g)) :
    Prop := schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ (j a).schemesCurvesDef = (j a').schemesCurvesDef

structure WittSubspaceStruct80 {k T J : Type} [Field k] [AddCommGroup T] (r : ℕ) (x : T → J → k) :
    Prop where
  ne : ∀ a, x a ≠ 0
  law : ∀ (i i' : J) (l : Fin (r - 2) → J), ∃ P : MvPolynomial (J ⊕ J) k,
    P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, r) ∧
      ∀ a b, MvPolynomial.eval (Sum.elim (x a) (x b)) P =
        x (a + b) i * x (a - b) i' * ∏ t, x b (l t)

end ExplicitBounds.WittSubspaceNs492

end

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

theorem witt_subspace_exists_lem_134 (k : IsSubmoduleEqPred10 Λ) :
    ∃ r : ℝ, ∀ z, ∃ l ∈ Λ, z + l ∈ Metric.closedBall (0 : Fin g → ℂ) r := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := exists_linearIndependent ℝ (Λ : Set (Fin g → ℂ))
  have := polynomial_rings_eq_lem_3516.setFinite.fintype
  refine ⟨∑ x : b, ‖x.1‖, fun z => ?_⟩
  have : z ∈ Submodule.span ℝ (Set.range ((↑) : b → _)) := by
    rw [Subtype.range_coe, polynomial_rings_eq_lem_4406, k.2]; trivial
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  refine ⟨∑ x : b, -⌊t x⌋ • x.1, sum_mem fun x _ => zsmul_mem (mvpoly_poly_eq_lem_1986 x.2) _, ?_⟩
  rw [mem_closedBall_zero_iff, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, norm_smul, Int.cast_neg, ← sub_eq_add_neg,
    Int.self_sub_floor, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

private theorem norm_abs_le_lem_160 (k : IsSubmoduleEqPred10 Λ) (r : ℝ) :
    {l : Λ | ‖l.1‖ ≤ r}.Finite := by
  have := (Λ.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.2 k.1)).eventually
    (isCompact_closedBall (0 : Fin g → ℂ) r).compl_mem_cocompact
  simpa [Filter.eventually_cofinite] using this

private theorem witt_subspace_ne_zero_of_diff_on_diff_lem (h : WittSubspaceNs772 Λ R) {W W' q q'} (a : R W q) (b : R W' q')
    {c : (Fin g → ℂ) → ℂ}
    (c1 : DifferentiableOn ℂ c (W ∩ W')) (c2 : ∀ z ∈ W ∩ W', q' z = c z • q z) {z}
    (hz : z ∈ W ∩ W') : c z ≠ 0 := fun c0 => by
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := ((h.artin_galois_prop_lem_1672 _ _ a).1.inter (h.artin_galois_prop_lem_1672 _ _ b).1).mem_nhds hz
  have matrix_linear_le_lem_368 := (d1.continuousOn.continuousAt o).mul (c1.continuousOn.continuousAt o)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := (((h.artin_galois_prop_lem_1672 _ _ a).2.2 z hz.1).and_eventually
    ((matrix_linear_le_lem_368.eventually_ne (y := 1) (by simp [c0])).and o)).exists
  have := d2 y h_val_hyp_172
  rw [c2 y h_val_hyp_172, smul_smul] at this
  exact y2 (smul_left_injective ℂ core_arithmetic_le_lem_1694 (this.symm.trans (one_smul _ _).symm))

theorem WittSubspaceNs772.witt_subspace_exists_lem_24 (h : WittSubspaceNs772 Λ R) (k : IsSubmoduleEqPred10 Λ) :
    ∃ φ, WittSubspaceStruct252 Λ R φ := by
  classical
  choose W₀ q₀ abelianHeightsDef_260 complexAnalyticDef_38 using h.ex
  choose ρ IsCoreArithmeticExistsPred468 hρ using fun x => Metric.nhds_basis_closedBall.mem_iff.1
    ((h.artin_galois_prop_lem_1672 _ _ (complexAnalyticDef_38 x)).1.mem_nhds (abelianHeightsDef_260 x))
  obtain ⟨r, hr⟩ := witt_subspace_exists_lem_134 k
  obtain ⟨T, -, hT⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).elim_nhds_subcover
    (fun x => Metric.ball x (ρ x)) fun x _ => Metric.ball_mem_nhds x (IsCoreArithmeticExistsPred468 x)
  choose! c c1 c2 using fun (i : T × Λ) W q (a : R W q) =>
    h.rel _ _ _ _ (h.convex_measure_exists_lem_240 i.2.1 i.2.2 _ _ (complexAnalyticDef_38 i.1.1)) a
  let χ : T × Λ → (Fin g → ℂ) → ℝ := fun i z => max 0 (ρ i.1.1 - dist (z + i.2.1) i.1.1)
  have h_cont_hyp_200 : ∀ i, Continuous (χ i) := fun i => by fun_prop
  have h_ne_zero_hyp_962 : ∀ i z, χ i z ≠ 0 → z + i.2.1 ∈ Metric.ball i.1.1 (ρ i.1.1) := fun i z n =>
    by_contra fun m => n (max_eq_left (sub_nonpos.2 (not_lt.1 m)))
  have mvpoly_poly_le_of_submodule_lem : LocallyFinite fun i => Function.support (χ i) := fun z => by
    refine ⟨_, Metric.ball_mem_nhds z one_pos, (Set.finite_iUnion fun x : T =>
      (norm_abs_le_lem_160 k (ρ x + ‖x.1‖ + ‖z‖ + 1)).image fun l => (x, l)).subset ?_⟩
    rintro ⟨x, l⟩ ⟨y, core_arithmetic_le_lem_1694, y2⟩
    refine Set.mem_iUnion.2 ⟨x, l, ?_, rfl⟩
    have a1 := h_ne_zero_hyp_962 _ _ core_arithmetic_le_lem_1694
    rw [mem_ball_iff_norm] at a1 y2
    have : l.1 = (y + l.1 - x.1) + x.1 - (y - z) - z := by abel
    change ‖l.1‖ ≤ _
    rw [this]
    linarith [norm_sub_le (y + l.1 - x.1 + x.1 - (y - z)) z,
      norm_sub_le (y + l.1 - x.1 + x.1) (y - z), norm_add_le (y + l.1 - x.1) x.1]
  let F : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → T × Λ → (Fin g → ℂ) → ℝ :=
    fun W q i z => χ i z * ‖c i W q z‖
  have sub : ∀ W q i, Function.support (F W q i) ⊆ Function.support (χ i) :=
    fun W q i z => left_ne_zero_of_mul
  have pos : ∀ W q, R W q → ∀ z ∈ W, 0 < ∑ᶠ i, F W q i z := fun W q a z hz => by
    refine finsum_pos (fun i => mul_nonneg (le_max_left _ _) (norm_nonneg _)) ?_
      ((mvpoly_poly_le_of_submodule_lem.subset (sub W q)).point_finite z)
    obtain ⟨l, l1, sqrtNormIntegralDef⟩ := hr z
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := Set.mem_iUnion₂.1 (hT sqrtNormIntegralDef)
    refine ⟨(⟨x, x1⟩, ⟨l, l1⟩), mul_pos (lt_max_of_lt_right (sub_pos.2 core_arithmetic_le_lem_5742)) (norm_pos_iff.2 ?_)⟩
    exact witt_subspace_ne_zero_of_diff_on_diff_lem h (h.convex_measure_exists_lem_240 l l1 _ _ (complexAnalyticDef_38 x)) a (c1 (⟨x, x1⟩, ⟨l, l1⟩) W q a) (c2 (⟨x, x1⟩,
      ⟨l, l1⟩) W q a)
      ⟨hρ x (Metric.ball_subset_closedBall core_arithmetic_le_lem_5742), hz⟩
  refine ⟨fun W q z => Real.log (∑ᶠ i, F W q i z), fun W q a => ?_,
    fun W q W' q' a b l hl z hz hz' => ?_⟩
  · refine ContinuousOn.log ?_ fun z hz => (pos W q a z hz).ne'
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_finsum (f := fun i (z : W) => F W q i z) (fun i => ?_)
      (((mvpoly_poly_le_of_submodule_lem.subset (sub W q)).preimage_continuous continuous_subtype_val).subset fun _ =>
        subset_rfl)
    refine (continuousOn_iff_continuous_domRestrict (f := F W q i) (s := W)).1 fun z hz =>
      ContinuousAt.continuousWithinAt ?_
    by_cases m : z + i.2.1 ∈ Metric.closedBall i.1.1 (ρ i.1.1)
    · exact (h_cont_hyp_200 i).continuousAt.mul ((c1 i W q a).continuousOn.continuousAt
        (((h.artin_galois_prop_lem_1672 _ _ (h.convex_measure_exists_lem_240 i.2.1 i.2.2 _ _ (complexAnalyticDef_38 i.1.1))).1.inter (h.artin_galois_prop_lem_1672 _ _ a).1).mem_nhds
          ⟨hρ _ m, hz⟩)).norm
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(continuous_add_const i.2.1).continuousAt.eventually
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds m)] with y hy
      exact (mul_eq_zero_of_left (by_contra fun n =>
        hy (Metric.ball_subset_closedBall (h_ne_zero_hyp_962 i y n))) _).symm
  · rw [Real.exp_log (pos W q a z hz), Real.exp_log (pos W' q' b _ hz'), finsum_mul, finsum_mul,
      ← finsum_comp_equiv ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)))]
    refine finsum_congr fun i => ?_
    have e : χ ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) z = χ i (z + l) := by
      simp [χ, add_assoc]
    simp only [F, e]
    by_cases n : χ i (z + l) = 0
    · simp [n]
    have m := hρ _ (Metric.ball_subset_closedBall (h_ne_zero_hyp_962 _ _ n))
    rw [c2 i W' q' b _ ⟨m, hz'⟩,
      c2 ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) W q a z
      ⟨by simpa [add_assoc] using m, hz⟩, norm_smul, norm_smul]
    simp [add_assoc, mul_left_comm, mul_assoc]

private theorem witt_subspace_eq_lem_2914 (h : H.IsHermitian) (z y : Fin g → ℂ) :
    matrixDef_234 H y z = star (matrixDef_234 H z y) := by
  simp only [matrixDef_234]
  rw [← star_dotProduct_star, star_star, star_mulVec, h.eq, dotProduct_mulVec]

private theorem witt_subspace_eq_lem_436 (z y x : Fin g → ℂ) :
    matrixDef_234 H (z + y) x = matrixDef_234 H z x + matrixDef_234 H y x := by
  simp only [matrixDef_234, mulVec_add, dotProduct_add]

private theorem witt_subspace_eq_lem_3006 (h : H.IsHermitian) (z y : Fin g → ℂ) :
    (matrixDef_234 H (z + y) (z + y)).re = (matrixDef_234 H z z).re + 2 * (matrixDef_234 H y z).re +
      (matrixDef_234 H y y).re := by
  have : (matrixDef_234 H z y).re = (matrixDef_234 H y z).re := by
    rw [witt_subspace_eq_lem_2914 h z y]; simp
  simp only [matrixDef_234, mulVec_add, dotProduct_add, star_add, add_dotProduct,
    Complex.add_re] at this ⊢
  linarith

private theorem exp_norm_exists_lem_18 {ϑ : (Fin g → ℂ) → I → ℂ} (h : WittSubspaceNs142 Λ H ϑ)
    (k : IsSubmoduleEqPred10 Λ) :
    ∃ C, ∀ z, ‖ϑ z‖ ≤ C * Real.exp (Real.pi / 2 * (matrixDef_234 H z z).re) := by
  obtain ⟨r, hr⟩ := witt_subspace_exists_lem_134 k
  have matrix_linear_le_lem_368 : Continuous fun z => ‖ϑ z‖ * Real.exp (-(Real.pi / 2 * (matrixDef_234 H z z).re)) := by
    have := h.diff.continuous
    simp only [matrixDef_234]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).bddAbove_image matrix_linear_le_lem_368.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := hr z
  obtain ⟨χ, c1, c2⟩ := h.convex_measure_exists_lem_240 l l1
  have := hC ⟨_, sqrtNormIntegralDef, rfl⟩
  simp only [c2, norm_smul, norm_mul, c1, one_mul, Complex.norm_exp,
    witt_subspace_eq_lem_3006 h.core_arithmetic_eq_lem_19180] at this
  rw [mul_right_comm, ← Real.exp_add] at this
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  convert this using 3
  rw [witt_subspace_eq_lem_2914 h.core_arithmetic_eq_lem_19180 z l]
  simp
  ring

private theorem exp_norm_le_lem_50 {ϑ : (Fin g → ℂ) → I →
    ℂ} (h : WittSubspaceNs142 Λ H ϑ)
    (k : IsSubmoduleEqPred10 Λ) (z v : Fin g → ℂ) :
    ∃ C, ∀ t : ℂ, ‖Complex.exp (-(Real.pi * (t * matrixDef_234 H v z))) • ϑ (z + t • v)‖ ≤
      C * Real.exp (Real.pi / 2 * (‖t‖ ^ 2 * (matrixDef_234 H v v).re)) := by
  obtain ⟨C, hC⟩ := exp_norm_exists_lem_18 h k
  refine ⟨C * Real.exp (Real.pi / 2 * (matrixDef_234 H z z).re), fun t => ?_⟩
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le).trans_eq ?_
  have e1 : matrixDef_234 H (t • v) z = t * matrixDef_234 H v z := by
    simp [matrixDef_234, mulVec_smul]
  have e2 : matrixDef_234 H (t • v) (t • v) = ((‖t‖ ^ 2 : ℝ) : ℂ) * matrixDef_234 H v v := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp [matrixDef_234, mulVec_smul, mul_assoc]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add, witt_subspace_eq_lem_3006 h.core_arithmetic_eq_lem_19180,
    e1, e2,
    Complex.re_ofReal_mul, Complex.neg_re, Complex.re_ofReal_mul]
  congr 2
  ring

private theorem witt_subspace_eq_lem_3566 {ϑ : (Fin g → ℂ) → I → ℂ} (h : WittSubspaceNs142 Λ H ϑ)
    (k : IsSubmoduleEqPred10 Λ) (z : Fin g → ℂ)
    {v : Fin g → ℂ} (core_arithmetic_eq_lem_15176 : (matrixDef_234 H v v).re ≤ 0) (t : ℂ) :
    Complex.exp (-(Real.pi * (t * matrixDef_234 H v z))) • ϑ (z + t • v) = ϑ z := by
  obtain ⟨C, hC⟩ := exp_norm_le_lem_50 h k z v
  have d : Differentiable ℂ fun t : ℂ =>
      Complex.exp (-(Real.pi * (t * matrixDef_234 H v z))) • ϑ (z + t • v) :=
    Differentiable.fun_smul (by fun_prop) (h.diff.comp (by fun_prop))
  have := d.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨|C|, by
    rintro _ ⟨s, rfl⟩
    refine (hC s).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) core_arithmetic_eq_lem_15176)⟩) t 0
  simpa using this

theorem WittSubspaceNs142.witt_subspace_exists_lem {ϑ : (Fin g → ℂ) → I → ℂ} (h : WittSubspaceNs142 Λ H ϑ)
    (k : IsSubmoduleEqPred10 Λ) (h₀ : ϑ ≠ 0) : H.PosSemidef ∧
    (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (matrixDef_234 H l l').im = n) ∧ ∀ v, H *ᵥ v = 0 → ∀ z,
      ϑ (z + v) = ϑ z := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₀
  refine ⟨.of_dotProduct_mulVec_nonneg h.core_arithmetic_eq_lem_19180 fun v => Complex.nonneg_iff.2 ⟨?_, ?_⟩,
    fun l hl l' hl' => ?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩
  · by_contra n
    have n' : (matrixDef_234 H v v).re < 0 := not_le.1 n
    obtain ⟨C, hC⟩ := exp_norm_le_lem_50 h k z v
    simp only [witt_subspace_eq_lem_3566 h k z n'.le] at hC
    have t : Tendsto (fun s : ℝ => C * Real.exp (Real.pi / 2 * (s ^ 2 * (matrixDef_234 H v v).re)))
      atTop
        (𝓝 (C * 0)) :=
          (Real.tendsto_exp_atBot.comp (((tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg
          n').const_mul_atBot (by positivity))).const_mul C
    rw [mul_zero] at t
    exact hz (norm_le_zero_iff.1 (ge_of_tendsto' t fun s => by simpa using hC s))
  · have := congrArg Complex.im (witt_subspace_eq_lem_2914 h.core_arithmetic_eq_lem_19180 v v)
    simp only [Complex.star_def, Complex.conj_im] at this
    change 0 = (matrixDef_234 H v v).im
    linarith
  · obtain ⟨χ, c1, c2⟩ := h.convex_measure_exists_lem_240 l hl
    obtain ⟨χ', d1, d2⟩ := h.convex_measure_exists_lem_240 l' hl'
    have e := c2 (z + l')
    rw [add_right_comm, d2, d2, c2, smul_smul, smul_smul, witt_subspace_eq_lem_436,
      witt_subspace_eq_lem_436] at e
    have e' := smul_left_injective ℂ hz e
    have n : χ * χ' ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (by simp [c1]))
      (norm_ne_zero_iff.1 (by simp [d1]))
    rw [mul_mul_mul_comm, mul_mul_mul_comm χ, mul_comm χ', ← Complex.exp_add,
      ← Complex.exp_add] at e'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ n e')
    refine ⟨m, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    have a1 : (Real.pi : ℂ) * (matrixDef_234 H l l' - star (matrixDef_234 H l l')) = m *
      (2 * Real.pi * Complex.I) := by
      rw [← witt_subspace_eq_lem_2914 h.core_arithmetic_eq_lem_19180]
      linear_combination hm
    have := congrArg Complex.im a1
    simp at this
    linarith
  · simpa [matrixDef_234, core_arithmetic_eq_lem_15176] using witt_subspace_eq_lem_3566 h k y (v := v) (by
      simp [matrixDef_234, core_arithmetic_eq_lem_15176]) 1

end ExplicitBounds.WittSubspaceNs492

end

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}
section
section
variable {G : Type} [AddCommGroup G] {c : G → ℂ} (c0 : ∀ a, c a ≠ 0)
  (q : ∀ a b, c (a + b) * c (a - b) * c 0 ^ 2 = c a ^ 2 * c b ^ 2)
include c0 q

private theorem witt_subspace_eq_lem_2400 (a b : G) (n : ℕ) :
    c (a + n • b) = (c (a + b) / c (a - b)) ^ n * c (a - n • b) := by
  have abelianHeightsDef_526 := div_ne_zero (c0 (a + b)) (c0 (a - b))
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [one_nsmul, pow_one, div_mul_cancel₀ _ (c0 _)]
  | more n h1 h2 =>
    have e1 := q (a + (n + 1) • b) b
    have e2 := q (a - (n + 1) • b) b
    rw [show a + (n + 1) • b + b = a + (n + 2) • b by simp only [succ_nsmul]; abel,
      show a + (n + 1) • b - b = a + n • b by simp only [succ_nsmul]; abel, h1, h2] at e1
    rw [show a - (n + 1) • b + b = a - n • b by simp only [succ_nsmul]; abel,
      show a - (n + 1) • b - b = a - (n + 2) • b by simp only [succ_nsmul]; abel] at e2
    generalize c (a + b) / c (a - b) = r at *
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero n abelianHeightsDef_526) (c0 (a - n • b)))
      (pow_ne_zero 2 (c0 0))) ?_
    linear_combination e1 - r ^ (2 * n + 2) * e2

theorem witt_subspace_eq_lem_2362 (a : G) : c (-a) = c a := by
  have e := q 0 a
  rw [zero_add, zero_sub] at e
  refine mul_right_cancel₀ (mul_ne_zero (c0 a) (pow_ne_zero 2 (c0 0))) ?_
  linear_combination e

private theorem witt_subspace_eq_lem_3098 (b : G) (n : ℕ) : c (n • b) = (c b / c 0) ^ n ^ 2 * c 0 := by
  have z := c0 0
  have abelianHeightsDef_526 := div_ne_zero (c0 b) z
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [z]
  | more n h1 h2 =>
    have e := q ((n + 1) • b) b
    rw [← succ_nsmul, show (n + 1) • b - b = n • b by rw [succ_nsmul, add_sub_cancel_right], h1, h2,
      ← div_mul_cancel₀ (c b) z] at e
    simp only [mul_div_cancel_right₀ _ z] at e
    generalize c b / c 0 = r at *
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (n ^ 2) abelianHeightsDef_526) (pow_ne_zero 3 z)) ?_
    linear_combination e

theorem witt_subspace_eq_lem_1116 {ρ : G → G → ℂ} {L : AddSubgroup G} (r₁ : ∀ a a' b,
    ρ (a + a') b = ρ a b * ρ a' b)
    (r₂ : ∀ a b, ρ a b * ρ b a = 1) (r₃ : ∀ a, ρ a a = 1)
    (convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ L, c (a + l) = ρ a l * c a) {n : ℕ} {a b : G} (ha : (n * (4 * n)) • a ∈ L)
    (hb : (n * (4 * n)) • b ∈ L) : c ((4 * n) • a) = c 0 ∧ ρ ((4 * n) • a) ((4 * n) • b) = 1 := by
  have abelianHeightsDef_526 : ∀ a b, ρ a b ≠ 0 := fun a b => left_ne_zero_of_mul_eq_one (r₂ a b)
  have z : ∀ b, ρ 0 b = 1 := fun b => mul_left_cancel₀ (abelianHeightsDef_526 0 b) (by rw [← r₁, add_zero, mul_one])
  have p1 : ∀ (k : ℕ) a b, ρ (k • a) b = ρ a b ^ k := fun k a b => by
    induction k with
    | zero => rw [zero_nsmul, z, pow_zero]
    | succ k ih => rw [succ_nsmul, r₁, ih, pow_succ]
  have p2 : ∀ (k : ℕ) a b, ρ a (k • b) = ρ a b ^ k := fun k a b => by
    rw [eq_inv_of_mul_eq_one_left (r₂ a _), p1, eq_inv_of_mul_eq_one_left (r₂ a b), inv_pow]
  have matrix_linear_eq_lem_8260 : ∀ a b, ρ a (-b) = ρ b a := fun a b => by
    rw [eq_inv_of_mul_eq_one_left (r₂ a _), inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by rw [← r₁, neg_add_cancel, z])
  generalize hK : n * (4 * n) = K at ha hb
  constructor
  · have e1 := convex_measure_exists_lem_240 0 _ ha
    have e2 := convex_measure_exists_lem_240 a _ ha
    rw [zero_add, z, one_mul, witt_subspace_eq_lem_3098 c0 q, mul_eq_right₀ (c0 0)] at e1
    rw [p2, r₃, one_pow, one_mul, ← succ_nsmul', witt_subspace_eq_lem_3098 c0 q, ← eq_div_iff (c0 0),
      show (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 by ring, pow_succ, pow_add, e1, one_mul,
      mul_eq_right₀ (div_ne_zero (c0 a) (c0 0))] at e2
    rw [witt_subspace_eq_lem_3098 c0 q, show (4 * n) ^ 2 = 2 * K * 2 by
      rw [← hK]; ring, pow_mul, e2, one_pow, one_mul]
  · have k : ∀ a b, K • b ∈ L → ρ a b ^ K = (c (a + b) / c (a - b)) ^ K * ρ b a ^ K :=
      fun a b hb => by
        have e := witt_subspace_eq_lem_2400 c0 q a b K
        rw [convex_measure_exists_lem_240 a _ hb, sub_eq_add_neg a (K • b), convex_measure_exists_lem_240 a _ (neg_mem hb), matrix_linear_eq_lem_8260, p1, p2,
          ← mul_assoc] at e
        exact mul_right_cancel₀ (c0 a) e
    have e1 := k a b hb
    have e2 := k b a ha
    rw [add_comm b, ← neg_sub a, witt_subspace_eq_lem_2362 c0 q] at e2
    have matrix_linear_eq_lem_9940 : ρ a b ^ K * ρ b a ^ K = 1 := by rw [← mul_pow, r₂, one_pow]
    rw [p1, p2, ← pow_mul, show 4 * n * (4 * n) = K * 4 by rw [← hK]; ring, pow_mul]
    generalize ρ a b ^ K = x, ρ b a ^ K = y, (c (a + b) / c (a - b)) ^ K = t at *
    have matrix_linear_eq_lem_662 : x * x = y * y := by linear_combination x * e1 - y * e2
    linear_combination x ^ 2 * matrix_linear_eq_lem_662 + (x * y + 1) * matrix_linear_eq_lem_9940

end

theorem witt_subspace_eq_of_mvpoly_poly_lem_280 {J : Type} [Fintype J] {P : MvPolynomial (J ⊕ J) ℂ}
    (h : P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, 2))
    (f : ℂ →+* ℂ) (s t : ℂ) (x y : J → ℂ) : P.eval₂ f (Sum.elim (s • x) (t • y)) =
      s ^ 2 * t ^ 2 * P.eval₂ f (Sum.elim x y) := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp [Prod.fst_sum, Prod.snd_sum] at e1 e2
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e1, e2]
  ring

section
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem diff_eq_of_mvpoly_poly_lem_2 (f : ℂ →+* ℂ) {v : E → J → ℂ} (h : ∀ i, Differentiable ℂ (v · i))
    (P : MvPolynomial J ℂ) : Differentiable ℂ fun x => P.eval₂ f (v x) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.fun_mul (h i)

theorem diff_on_diff_prop_lem_18 {W : Set E} {p q : E → J → ℂ} {c : E → ℂ} (hp : ∀ i,
    DifferentiableOn ℂ (p · i) W)
    (hq : ∀ i, DifferentiableOn ℂ (q · i) W) (h₀ : ∀ z ∈ W, q z ≠ 0)
    (h : ∀ z ∈ W, p z = c z • q z) : DifferentiableOn ℂ c W := fun x hx => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h₀ x hx)
  have k : ∀ z ∈ W, q z i ≠ 0 → c z = p z i * (q z i)⁻¹ := fun z hz n => by
    rw [h z hz, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ n]
  refine ((hp i x hx).fun_mul ((hq i x hx).fun_inv hi)).congr_of_eventuallyEq ?_ (k x hx hi)
  filter_upwards [self_mem_nhdsWithin, (hq i x hx).continuousWithinAt.eventually_ne hi] using k

end

theorem witt_subspace_exists_lem_152 {a : MatrixStruct42 (Fin g)} (h : a ∈ wittSubspaceDef_940 g) :
    ∃ l, a = wittSubspaceDef_170 l := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [wittSubspaceDef_170]⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l + l', by ext <;> simp [wittSubspaceDef_170]⟩
  | neg x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨-l, by ext <;> simp [wittSubspaceDef_170]⟩

noncomputable def core_arithmetic_eq_lem_3488 (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem witt_subspace_mem_lem_492 {Γ : AddSubgroup (MatrixStruct42 (Fin g) × MatrixStruct42 (Fin g))} (h : ∀ a,
    ∃ a', (a, a') ∈ Γ) {K : ℕ}
    (hK : K ≠ 0) : ∃ U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g), ∀ a, K • a ∈ wittSubspaceDef_940 g →
      (a, U a) ∈ Γ := by
  have K0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK
  choose m hm using fun i => h ((K : ℝ)⁻¹ • core_arithmetic_eq_lem_3488 g i)
  refine ⟨(core_arithmetic_eq_lem_3488 g).constr ℝ fun i => (K : ℝ) • m i, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := witt_subspace_exists_lem_152 ha
  have e : wittSubspaceDef_170 l = ∑ i, Sum.elim l.1 l.2 i • core_arithmetic_eq_lem_3488 g i :=
    ((core_arithmetic_eq_lem_3488 g).sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      rcases i with i | i <;> simp [core_arithmetic_eq_lem_3488, wittSubspaceDef_170])
  rw [e, ← Nat.cast_smul_eq_nsmul ℝ, ← eq_inv_smul_iff₀ K0] at hl
  convert sum_mem fun i (_ : i ∈ Finset.univ) => zsmul_mem (hm i) (Sum.elim l.1 l.2 i) using 1
  refine Prod.ext ?_ ?_ <;> simp only [hl, Finset.smul_sum, smul_comm (K : ℝ)⁻¹, map_sum, map_zsmul,
    map_smul, Module.Basis.constr_basis, Prod.smul_mk, Prod.fst_sum, Prod.snd_sum,
      inv_smul_smul₀ K0,
    smul_inv_smul₀ K0]

theorem witt_subspace_eq_lem_2022 (z z' y y' : Fin g → ℂ) :
    matrixDef_234 H (z + z') (y + y') = matrixDef_234 H z y + matrixDef_234 H z y' + matrixDef_234 H
      z' y + matrixDef_234 H z' y' := by
  simp only [matrixDef_234, star_add, mulVec_add, add_dotProduct, dotProduct_add]
  ring

theorem witt_subspace_eq_lem_1926 (h : H.IsHermitian) (z y : Fin g → ℂ) :
    matrixDef_234 H y z = starRingEnd ℂ (matrixDef_234 H z y) := by
  rw [matrixDef_234, matrixDef_234, starRingEnd_apply, ← star_dotProduct_star, star_star,
    star_mulVec, h.eq,
    dotProduct_mulVec]

theorem diff_eq_lem_110 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h : H.IsHermitian)
    (k : ∀ a b, (matrixDef_234 H (matrixDef_640 Ω a) (matrixDef_640 Ω b)).im = 16 * wittSubspaceDef_82 a
      b) : ∃ f : (Fin g → ℂ) → ℂ,
      Differentiable ℂ f ∧ ∀ a, f (matrixDef_640 Ω a) = matrixDef_234 H (matrixDef_640 Ω a)
        (matrixDef_640 Ω a) +
        32 * Complex.I * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a) := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  let v : (Fin g → ℂ) → Fin g → ℂ :=
    fun y => star y ᵥ* H + (32 * Complex.I) • matrixDef_856 (P.symm y).1
  have e : ∀ a b, v (P b) ⬝ᵥ P a = matrixDef_234 H (P a) (P b) + 32 * Complex.I *
    (matrixDef_856 b.1 ⬝ᵥ P a) :=
    fun a b => by simp [v, matrixDef_234, dotProduct_mulVec]
  have IsMatrixSumEqPred2 : ∀ y z, v y ⬝ᵥ z = v z ⬝ᵥ y := fun y z => by
    obtain ⟨b, rfl⟩ := P.surjective y
    obtain ⟨a, rfl⟩ := P.surjective z
    have e1 := Complex.sub_conj (matrixDef_234 H (P a) (P b))
    have e2 : matrixDef_856 b.1 ⬝ᵥ Ω *ᵥ matrixDef_856 a.1 = matrixDef_856 a.1 ⬝ᵥ Ω *ᵥ matrixDef_856
      b.1 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h_step_hyp_61992.1.eq, dotProduct_comm]
    have matrix_linear_eq_lem_9940 : ((wittSubspaceDef_82 a b : ℝ) : ℂ) = matrixDef_856 a.1 ⬝ᵥ matrixDef_856 b.2 -
      matrixDef_856 b.1 ⬝ᵥ matrixDef_856 a.2 := by
      simp [wittSubspaceDef_82, matrixDef_856, dotProduct, mul_comm]
    rw [e, e, witt_subspace_eq_lem_1926 h (P a)]
    rw [hP] at e1 ⊢
    rw [k] at e1
    push_cast at e1
    simp only [matrixDef_640, dotProduct_add] at e1 ⊢
    linear_combination e1 + 32 * Complex.I * e2 + 32 * Complex.I * matrix_linear_eq_lem_9940
  refine ⟨fun z => ∑ i, z i * (v (Pi.single i 1) ⬝ᵥ z), ?_, fun a => ?_⟩
  · simp only [dotProduct]
    fun_prop
  · rw [← hP, ← e]
    simp only [IsMatrixSumEqPred2 (Pi.single _ 1), dotProduct_single, mul_one]
    exact dotProduct_comm _ _

end

end ExplicitBounds.WittSubspaceNs492

end
