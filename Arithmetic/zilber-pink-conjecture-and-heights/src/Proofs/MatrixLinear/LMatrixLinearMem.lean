import Proofs.MatrixLinear.LMatrixLinear1410
import Proofs.CoreArithmetic.LDerivEqCont

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
open Filter Topology
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_linear_mem_lem_254 (h : D.ArtinGaloisNs1668 U y) : D.ArtinGaloisNs1668 (D.cen U) y :=
  ⟨h.1, fun z a w b => matrix_linear_iff_lem_1120.2 fun x c => by rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1120.1 a x c, matrix_linear_iff_lem_1120.1 b x c, sum_eq_zero_lem_176, zero_mulVec,
    mulVec_zero, add_zero], fun z a => matrix_linear_iff_lem_1038.2 fun x c => by
      rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 a) x c, mulVec_zero, add_zero, matrix_eq_lem_1910 x, matrix_linear_eq_lem_11984, neg_mulVec,
        matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 a) _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 x c), neg_zero]⟩
theorem submodule_iff_lem_168 (h : D.deriv_sum_eq_of_coeff_lem U = ⊥) : ∀ x ∈ matrixLinearDef_666 U, ∀ z ∈ matrixLinearDef_666 U, ad D.L ℝ x *ᵥ z = 0 :=
  fun x a z b => matrix_linear_iff_lem_1038.1 (matrix_linear_iff_lem_238.2 (fun w c => matrix_linear_iff_lem_1120.2 fun v e =>
    h.le (Submodule.subset_span ⟨v, e, w, c, rfl⟩)) b) x a
theorem matrix_linear_iff_lem_880 (h : y ∈ D.X) : D.CombinatoricsGraphNs366 y ↔ matrixLinearDef_666 (D.submoduleDef_14 y) ⊓ D.pp y = ⊥ := by
  have M := matrix_linear_eq_lem_13516 h
  refine ⟨fun c => eq_bot_iff.2 fun w a => neg_eq_zero.1 (by
    rw [← matrix_linear_eq_lem_10982 h a.2, submodule_iff_lem_168 c.2 y M.2.2 w a.1, mulVec_zero]), fun c => ⟨h, Submodule.span_eq_bot.2 ?_⟩⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  refine matrix_linear_iff_lem_1120.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ matrixLinearDef_666 U}) ⟨(matrix_linear_mem_lem_254 (abelian_heights_eq_lem_404 M)).2.1, matrix_linear_iff_lem_1038.2 fun w e => ?_⟩ b) x a
  rw [matrix_eq_lem_1910, neg_eq_zero]
  exact c.le ⟨matrix_linear_mem_of_submodule_lem_232 (abelian_heights_eq_lem_404 M).2.2 w e, w, rfl⟩

section
open scoped Matrix.Norms.Operator
theorem matrix_linear_mem_of_submodule_lem_10 {n : ℕ} {V : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {A : CoreArithmeticNs1920 n ℝ} (h : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp A *ᵥ v ∈ V := by
  let S : Subalgebra ℝ (CoreArithmeticNs1920 n ℝ) := ⟨⟨⟨⟨{A | ∀ v ∈ V, A *ᵥ v ∈ V}, fun a b v c => by
    rw [← mulVec_mulVec]; exact a _ (b v c)⟩, fun v c => (one_mulVec v).symm ▸ c⟩, fun a b v c =>
    (add_mulVec _ _ v).symm ▸ add_mem (a v c) (b v c), fun v _ => (zero_mulVec v).symm ▸ zero_mem V⟩, fun r v c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r c⟩
  exact NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem matrix_linear_eq_lem_11066 {n : ℕ} (a : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] CoreArithmeticNs1920 n ℝ) (P : CoreArithmeticNs1920 n ℝ) (y : IsPolynomialRingsEqPred490 n ℝ) : ∃ f : IsPolynomialRingsEqPred490 n ℝ →L[ℝ] IsPolynomialRingsEqPred490 n ℝ,
    (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧ HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : CoreArithmeticNs1920 n ℝ →L[ℝ] IsPolynomialRingsEqPred490 n ℝ →L[ℝ] IsPolynomialRingsEqPred490 n ℝ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : CoreArithmeticNs1920 n ℝ →L[ℝ] CoreArithmeticNs1920 n ℝ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  exact ⟨_, fun v => by simp [B, add_comm]; rfl, ((B.hasStrictFDerivAt.comp 0 (h1.comp 0
    a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩
end

theorem matrix_linear_exists_of_submodule_lem_38 {V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) {O} (o : O ∈ 𝓝 y) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ x ∈ O, x ∈ D.X ∧ x ∈ V ∧ ad D.L ℝ t *ᵥ x = 0 := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := matrix_linear_eq_lem_11066 (matrixDef_478 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  obtain ⟨g, -, g2⟩ := matrix_linear_eq_lem_11066 (matrixDef_478 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) 0 y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← matrix_linear_eq_lem_13338, zero_mulVec, add_zero, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, matrix_eq_lem_1910 (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2 g2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  have e0 : exp (ad D.L ℝ (ad D.L ℝ y *ᵥ 0)) = 1 := by rw [mulVec_zero, sum_eq_zero_lem_176, NormedSpace.exp_zero]
  simp only [map_zero, e0, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, sum_eq_zero_lem_176,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine ((ContinuousAt.comp (f := V.subtypeL) (x := 0) g2.continuousAt V.subtypeL.continuous.continuousAt).eventually_mem
    (by simpa [sum_eq_zero_lem_176] using o)).mono fun v a => ?_
  have k := matrix_linear_mem_of_submodule_lem_10 (s _ (s y m v v.2))
  refine ⟨_, a, cont_mem_lem_18 _ h, k y m, ?_⟩
  rw [hπ _ (by exact k _ (add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))))]
  refine ((core_arithmetic_mem_lem_320 _).matrix_linear_le_of_matrix_lem_2 _ _).symm.trans ?_
  rw [matrix_eq_lem_1910 (_ + _), mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_986, matrix_linear_eq_lem_10982 (x := ad D.L ℝ y *ᵥ _) h ⟨_, rfl⟩]
  simp

theorem finrank_submodule_eq_lem_24 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) : F.IsAbsMemPred16 := by
  refine fun D => ⟨?_, fun y h => (matrix_linear_iff_lem_880 h).trans (by
    rw [← Submodule.finrank_eq_zero, finrank_eq_lem_152 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 h)), PolynomialRingsNs280.sd]; omega), fun U y h =>
      mem_closure_iff_nhds.2 fun O o => ?_⟩
  · have : Countable (MatrixLinearNs1520 D.n) := Function.Surjective.countable
      (f := fun s : Finset (IsPolynomialRingsEqPred490 D.n ℚ) => Submodule.span ℚ (s : Set (IsPolynomialRingsEqPred490 D.n ℚ))) fun U => IsNoetherian.noetherian U
    refine Set.MapsTo.countable_of_injOn (Set.mapsTo_univ D.submoduleDef_14 _) (fun x a y b e => ?_) Set.countable_univ
    obtain ⟨c, c1, c2⟩ := artinGaloisDef_50 hc co b.1 a.1
    have M := matrix_linear_eq_lem_13516 b.1
    exact sub_eq_zero.1 ((c2 ⊥ (fun _ _ z k => (congrArg _ k).trans (mulVec_zero _)) fun z k =>
      (congrArg _ k).trans (mulVec_zero _)).2 (((matrix_linear_iff_lem_880 b.1).1 b).le ⟨(c2 _ (matrix_linear_iff_lem_510 M.2.1) (matrix_linear_iff_lem_510 M.2.1 y M.2.2)).1
        (sub_mem (e ▸ (matrix_linear_eq_lem_13516 a.1).2.2) M.2.2), c1⟩))
  have c : Continuous (ad D.L ℝ) := (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
  obtain ⟨p, p1, q, witt_subspace_eq_lem_336, polynomialRingsDef_1072⟩ := eventually_prod_iff.1 (nhds_prod_eq.ge ((((c.comp continuous_fst).add (continuous_const.add
    ((c.comp continuous_snd).pow 2))).matrix_det.continuousAt (x := (y, y))).eventually_ne (det_ne_zero_of_right_inverse
      (A := ad D.L ℝ y + (1 + ad D.L ℝ y ^ 2)) (B := 1 + ad D.L ℝ y ^ 2 - ad D.L ℝ y) (by
        linear_combination (norm := noncomm_ring) ad D.L ℝ y * (connectedComponentIn_subset _ _ h.1).1))))
  have d : y ∈ closure (matrix_linear_prop_of_prime_lem_26 '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ))) := by
    refine Submodule.span_induction (fun _ a => subset_closure a) (subset_closure ⟨0, U.zero_mem,
      funext fun _ => Rat.cast_zero⟩) (fun _ _ _ _ a b => map_mem_closure₂ continuous_add a b ?_)
      (fun t _ _ a => map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_) h.2.2
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, add_mem a b, matrix_linear_eq_lem_13676 u v⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, U.smul_mem t b, funext fun _ => Rat.cast_mul _ _⟩
  have f := matrix_linear_exists_of_submodule_lem_38 h.1 (matrix_linear_iff_lem_510 h.2.1) h.2.2 (inter_mem o witt_subspace_eq_lem_336)
  rw [nhds_subtype_eq_comap, eventually_comap] at f
  obtain ⟨_, ⟨t1, t2⟩, t, matrix_linear_le_lem_2088, rfl⟩ := mem_closure_iff_nhds.1 d _ (p1.and f)
  obtain ⟨x, ⟨x0, x1⟩, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := t2 ⟨_, submodule_iff_lem_144 matrix_linear_le_lem_2088⟩ rfl
  refine ⟨x, x0, ⟨core_arithmetic_le_lem_5742, sub_mem core_arithmetic_le_lem_5916 h.2.2⟩, (matrix_linear_iff_lem_880 core_arithmetic_le_lem_5742).2 (eq_bot_iff.2 fun w a => eq_zero_of_mulVec_eq_zero (polynomialRingsDef_1072 t1 x1) ?_)⟩
  have z : ∀ w, w ∈ matrixLinearDef_666 (Submodule.comap (ad D.L ℚ t).mulVecLin ⊥) ↔ ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ w = 0 := fun w => by
    rw [submodule_matrix_iff_lem_6, matrix_eq_lem_2154, eq_bot_iff.2 (submodule_iff_lem_198.2 fun v (e : v = 0) => e ▸ funext fun _ => Rat.cast_zero),
      Submodule.mem_bot]
  show (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t) + (1 + ad D.L ℝ x ^ 2)) *ᵥ w = 0
  rw [add_mulVec, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, matrix_linear_eq_lem_10982 core_arithmetic_le_lem_5742 a.2, add_neg_cancel, add_zero]
  refine (z w).1 (matrix_linear_iff_lem_238.2 (sInf_le (s := {U | D.Sub U ∧ x ∈ matrixLinearDef_666 U}) ⟨fun u b v e => ?_, (z x).2 core_arithmetic_le_lem_306⟩) a.1)
  replace b : ad D.L ℚ t *ᵥ u = 0 := b
  replace e : ad D.L ℚ t *ᵥ v = 0 := e
  show ad D.L ℚ t *ᵥ ad D.L ℚ u *ᵥ v = 0
  rw [matrix_linear_eq_lem_128, b, e, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]

end PureShimura.L
