import Proofs.CoreArithmetic.LCoreArithmeticIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : PolynomialRingsNs280} {y b : IsPolynomialRingsEqPred490 D.n ℝ} {w : IsPolynomialRingsEqPred490 D.n ℂ}

theorem matrix_linear_eq_lem_8022 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (e : D.artinGaloisDef_152 y *ᵥ w = -I • w) : MatrixLinearNs2814 D.L (D.e2 w) ∧ D.e2 w * matrixLinearDef_1088 (-ad D.L ℂ w) = 1 := by
  have k := core_arithmetic_eq_lem_17396 (L := D.L) (mvpoly_poly_eq_lem_10 y) w
  rw [show IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) *ᵥ w = w by rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ w = _ from e, smul_smul]; simp] at k
  have c := core_arithmetic_eq_lem_23454 h
  unfold CoreArithmeticNs158 at c
  have := (sum_le_lem_4 (H := -IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) (W := ad D.L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  exact ⟨core_arithmetic_eq_lem_6198 this, core_arithmetic_eq_lem_2490 this⟩
theorem matrix_linear_iff_of_submodule_lem_54 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (m : b ∈ matrixLinearDef_486 D.L y) {U : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (s : Lie.Sub D.L U)
    (t : ∀ x ∈ U, ad D.L ℝ y *ᵥ x ∈ U) : absDef_232 D.L y b - y ∈ U ↔ b ∈ U := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · let V := Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (U : Set (IsPolynomialRingsEqPred490 D.n ℝ)))
    have k : ∀ z, (∀ x ∈ U, ad D.L ℝ z *ᵥ x ∈ U) → ∀ v ∈ V, D.pm z *ᵥ v ∈ V := fun z a v q => by
      have : ∀ v ∈ V, D.artinGaloisDef_152 z *ᵥ v ∈ V := (Submodule.span_le (p := V.comap (D.artinGaloisDef_152 z).mulVecLin)).2
        (Set.image_subset_iff.2 fun x c => Submodule.subset_span ⟨_, a x c, (matrix_linear_mem_lem_1208 z x).symm⟩)
      rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact V.smul_mem _ (sub_mem (V.smul_mem _ (this v q)) (this _ (this v q)))
    have linear_recurrence_eq_lem_486 := k y t
    have linear_recurrence_eq_lem_500 := k (absDef_232 D.L y b) fun x c => by
      rw [← sub_add_cancel (absDef_232 D.L y b) y, matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (s _ d x c) (t x c)
    have u := (det_ne_zero_lem_106 h m).isUnit
    obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (D.pm (absDef_232 D.L y b) * D.pm y +
      (1 - D.pm (absDef_232 D.L y b)) * (1 - D.pm y)).mulVecLin.restrict (p := V) (q := V) fun v q => by
        rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
        exact add_mem (linear_recurrence_eq_lem_500 _ (linear_recurrence_eq_lem_486 v q)) (sub_mem (sub_mem q (linear_recurrence_eq_lem_486 v q)) (linear_recurrence_eq_lem_500 _ (sub_mem q (linear_recurrence_eq_lem_486 v q)))))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (congrArg Subtype.val e)))
      ⟨_, linear_recurrence_eq_lem_500 _ (Submodule.subset_span ⟨_, neg_mem d, rfl⟩)⟩
    replace q : _ *ᵥ v.1 = D.pm (absDef_232 D.L y b) *ᵥ mvpoly_poly_eq_lem_10 (-(absDef_232 D.L y b - y)) := congrArg Subtype.val q
    rw [neg_sub, matrix_linear_eq_lem_11858, map_sub, mulVec_sub, ← matrix_linear_eq_lem_11858, ← matrix_linear_eq_lem_11858, (matrix_linear_eq_lem_10932 (D := D) (y := absDef_232 D.L y b)
      ((matrix_linear_eq_zero_lem_986 _).trans (zero_smul ℂ _).symm)).1, mul_zero, mul_zero, sub_zero, mul_zero, zero_smul, sub_zero] at q
    rw [← matrix_linear_mem_lem_1394 y b, ← matrix_linear_eq_lem_3852 h m, PolynomialRingsNs280.co, ← q, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
    refine Submodule.span_induction (p := fun v _ => ∀ c : ℂ, (fun i => ((c • v) i).re) ∈ U) ?_ (fun c => ?_) (fun v v' _ _ a a' c => ?_)
      (fun c' v _ a c => ?_) v.2 I
    · rintro _ ⟨x, a, rfl⟩ c
      exact Set.mem_of_eq_of_mem (funext fun i => by simp [mvpoly_poly_eq_lem_10]) (U.smul_mem c.re a)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) U.zero_mem
    · rw [smul_add]; exact add_mem (a c) (a' c)
    · rw [smul_smul]; exact a _
  · obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (1 - ad D.L ℝ b).mulVecLin.restrict (p := U) (q := U) fun v q => by
        rw [mulVecLin_apply, sub_mulVec, one_mulVec]; exact sub_mem q (s b d v q))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_iff_lem_14 m)) (congrArg Subtype.val e)))
      ⟨_, U.smul_mem (-2) (t b d)⟩
    replace q : (1 - ad D.L ℝ b) *ᵥ v.1 = (-2 : ℝ) • ad D.L ℝ y *ᵥ b := congrArg Subtype.val q
    rw [← (cont_iff_lem (y' := v.1 + y) m).2 (by rw [mulVec_add, q, sub_mulVec, add_mulVec, matrix_eq_lem_1910 b]; module), add_sub_cancel_right]
    exact v.2

theorem matrix_linear_eq_lem_10916 : Lie.IsFinrankClosedConvexExistsPred := fun n L J h => by
  let D : PolynomialRingsNs280 := ⟨n, L, J, h⟩
  have x : J ∈ D.X := mem_connectedComponentIn h
  rw [matrix_linear_eq_lem_2424 (D := D) h]
  refine ⟨⟨fun b m => (closed_eq_lem_2 h).1.ge ⟨b, m, rfl⟩, fun b m b' m' e => ?_, (closed_eq_lem_2 h).1.le⟩, convex_eq_lem_12,
    (compact_closed_abs_le_lem h).isBounded.subset fun b m => ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, (closed_eq_lem_2 h).2, ?_, fun y m => ?_,
    fun b m => ?_⟩
  · rw [← matrix_linear_mem_lem_1394 (D := D) J b, ← matrix_linear_eq_lem_3852 h m, show absDef_232 D.L J b = absDef_232 D.L J b' from e, matrix_linear_eq_lem_3852 h m', matrix_linear_mem_lem_1394]
  · have := finrank_eq_lem_152 (D := D) (U := ⊤) ⟨x, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
    rw [PolynomialRingsNs280.finrankDef_12, show matrixLinearDef_666 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => matrix_linear_mem_lem_2534, top_inf_eq] at this
    exact (submodule_eq_lem_448 D J x).2.1 ▸ this
  · obtain ⟨b, q, rfl⟩ := (closed_eq_lem_2 h).1.le m
    obtain ⟨Y, p, e, -⟩ := matrix_linear_exists_lem_1332 h q
    exact ⟨Y, (matrix_linear_iff_lem_396 (D := D)).2 p, ⟨IsUnit.of_mul_eq_one _ (matrix_exp_eq_lem _), core_arithmetic_mem_lem_320 Y⟩, e⟩
  obtain ⟨a, i⟩ := matrix_linear_eq_lem_8022 (D := D) h (matrix_linear_eq_lem_12942 m.1)
  obtain ⟨t1, t2⟩ := matrix_linear_eq_lem_9360 x m
  refine ⟨⟨IsUnit.of_mul_eq_one _ i, a⟩, fun B f => ⟨t1, ?_, (rank_mul_eq_right_of_isUnit_det _ (of B)
    (isUnit_det_of_right_inverse i)).trans f.2.2⟩, fun U => matrix_linear_iff_of_submodule_lem_54 (D := D) h m⟩
  ext k j
  have u : CoreArithmeticNs3786 L (mvpoly_poly_eq_lem_10 J) fun k => B k j := (core_arithmetic_iff_lem_1020 D J ▸ (core_arithmetic_iff_lem_386 (D := D) h).2 (funext fun k => by
    rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]; exact congrFun₂ f.2.1 k j) :)
  have := (core_arithmetic_iff_lem_386 (matrix_linear_mem_lem_2604 t1)).1 ((congrArg (· *ᵥ _) (core_arithmetic_iff_lem_1020 D _)).trans
    ((CoreArithmeticNs3786.statement_type_bridge (core_arithmetic_eq_lem_23454 (matrix_linear_mem_lem_2604 t1)) (a.IsCoreArithmeticLtPred24 i (core_arithmetic_eq_lem_23454 h)) (core_arithmetic_iff_lem_1020 D _ ▸ t2 :) _).2 (a.up i u)))
  rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400] at this
  exact congrFun this k


end PureShimura.L
