import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs646CoreArithmeticEq

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs646
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.MatrixLinearNs832.Q (card_sum_le_lem_134)
open PureShimura.LT.A (B)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_linear_eq_of_matrix_lem_974 CoreArithmeticNs3214)
open PureShimura.CoreArithmeticNs3762 (IsFinrankEqZeroPred coeff_deg_sum_mem_lem)
open PureShimura.Top.MatrixLinearNs2288 (matrix_linear_eq_zero_of_inj_lem_4)
variable {Φ : ℕ → ℕ} {S : WittSubspaceNs1120}
theorem matrix_linear_exists_lem_1108 (tensor_liouville_eq_lem : PureShimuraBounds.M.MatrixLinearNs1772 Φ) {D : PolynomialRingsNs280} {R : ℕ} (s : PureShimuraBounds.ArtinGaloisNs818 D R) :
    ∃ E, LinearRecurrenceNs142 D E ∧ (∀ x, IsAbsIffPred30 D x ↔ E *ᵥ x = x) ∧ PureShimuraBounds.M.IsAbsLtPred38 (Φ R) fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, matrix_linear_eq_lem_2184⟩ := MatrixLinearNs826.MatrixLinearNs1796.ex D
  obtain ⟨sq, matrix_linear_eq_lem_13958, -⟩ := MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_lem_10350 D e matrix_linear_eq_lem_2184
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have mvpoly_poly_eq_lem_1066 : ∀ y, r e *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (e *ᵥ y) := fun y => (matrix_linear_eq_of_matrix_lem_1158 e y).symm
  replace matrix_linear_eq_lem_13958 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := matrix_linear_eq_lem_13958
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, matrix_linear_eq_lem_7996, (matrix_linear_eq_lem_13958 x).1, (matrix_linear_eq_lem_13958 x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun i => PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun j => PureShimuraBounds.M.matrix_linear_mem_lem_848 ((tensor_liouville_eq_lem D R e s matrix_linear_eq_lem_2184).1 i j)) fun p v _ h i j =>
      sub_mem (matrix_linear_lt_lem_400 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => matrix_linear_eq_zero_lem_210 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_lem_2184.1 y t, ← mvpoly_poly_eq_lem_1066, ← (matrix_linear_eq_lem_13958 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (matrix_linear_eq_lem_13958 x).2, ← mulVec_mulVec, show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [mvpoly_poly_eq_lem_10, q], mvpoly_poly_eq_lem_1066, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (h y t))) (matrix_linear_eq_lem_2184.2 _).1
theorem matrix_linear_prop_lem_942 (g : PureShimuraBounds.PolynomialRingsNs712 Φ) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_lem_368 : MatrixLinearNs806.IsMatrixLinearEqPred1664) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 Φ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 Φ S) (tensor_liouville_eq_lem : PureShimuraBounds.M.MatrixLinearNs1772 Φ)
    (mvpolyPolySuppDef_90 : PureShimuraBounds.M.PolynomialRingsNs1888 Φ) (sub : PureShimuraBounds.M.IsMatrixLinearExistsPred206 Φ) (rc : PureShimuraBounds.M.IsMatrixLinearEqPred1168 Φ S) (combinatorics_graph_eq_lem_3540 : PureShimuraBounds.M.IsMatrixLinearEqPred2014 Φ S) : PureShimuraBounds.M.MeasurableAbsStruct (PureShimuraBounds.IsCombinatoricsGraphLePred60 Φ) S := by
  rintro D C c 𝔱 R - abs_lt_lem_418
  have ch := g.complex_analytic_eq_lem_4 abs_lt_lem_418.1.1
  have nR : D.n ≤ R := abs_lt_lem_418.1.2.1.1
  have b := abs_lt_lem_418.2.1
  obtain ⟨d, d1, d0, G⟩ := mvpolyPolySuppDef_90 D c 𝔱 R abs_lt_lem_418
  obtain ⟨E, ce, kl, sumZmodDef_10⟩ := matrix_linear_exists_lem_1108 tensor_liouville_eq_lem abs_lt_lem_418.1
  choose D₁ h_step_hyp_8978 φ z l s _ using fun U : {U // IsFinrankEqZeroPred c 𝔱 U} => sub D c 𝔱 R abs_lt_lem_418 U U.2
  have mk := PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun U => PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (matrix_linear_le_lem_842.abs_exists_lem (Φ (Φ R))) (fun p v _ h σ t =>
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (D₁ U) _ 3 (Φ R) (s U).1 PureShimuraBounds.M.norm_abs_le_lem_8 (matrix_linear_iff_lem_120 _ _ _ (l U).one.1.1).1 (s U).2.2.1 σ (h σ t)).2.1) le_rfl
  have r := fun U => rc _ _ _ _ (l U).one.1 rfl (s U)
  have o : MatrixLinearNs2814 D.L (1 : CoreArithmeticNs1920 D.n ℚ) ∧ ∀ a, CoreArithmeticNs3214 D c a → coeff_deg_sum_mem_lem 1 *ᵥ LT.A.coeff_deg_sum_mem_lem a = LT.A.coeff_deg_sum_mem_lem a := ⟨fun x => by simp, fun a _ => by rw [matrix_mem_lem_142, one_mulVec]⟩
  have a := PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 mk sumZmodDef_10) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.prime_coprime_val_eq_lem d0) (PureShimuraBounds.M.prime_coprime_val_eq_lem three_pos))
  refine ⟨⟨PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 a (PureShimuraBounds.M.prime_eq_lem_202 (PureShimuraBounds.M.card_prod_zmod_mem_lem g (Φ R) D.n d0))) (PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun U => (r U).1))
      (fun p v hp ⟨⟨⟨⟨mk, sumZmodDef_10⟩, dp, _⟩, al⟩, h⟩ M AlgClosureLoc2 σ u F m => complex_analytic_eq_lem_432 hp b G dp m ce kl sumZmodDef_10 o.1 o.2 (mul_pos AlgClosureLoc2.1 d0) fun U t => ?_) (by omega),
    PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.matrix_linear_prop_of_prime_lem_28 fun U => (r U).2) (PureShimuraBounds.M.matrix_linear_eq_lem_5428 (Φ (Φ R)))) (PureShimuraBounds.M.prime_eq_lem_224 a))
      (fun p v hp ⟨⟨h, sp⟩, ⟨mk, sumZmodDef_10⟩, dp, core_arithmetic_ne_zero_lem_70⟩ M j matrixDef_390 => ?_) (by omega)⟩,
    PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.matrix_linear_prop_of_prime_lem_28 fun U => combinatorics_graph_eq_lem_3540 _ _ _ _ (l U).one.1 rfl (s U)) (PureShimuraBounds.M.prime_eq_lem_224 a))
      (fun p v hp ⟨h, ⟨mk, _⟩, dp, _⟩ σ u π F m e => mvpolyPolyDef_182 hp b G dp m ?_ fun U t => ?_) (by omega)⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m (by simpa using ⟨AlgClosureLoc2.1, d0⟩), h _ _ (core_arithmetic_eq_lem_17296 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (matrix_linear_eq_zero_of_inj_lem_4 (l ⟨U, t⟩).mvpoly_poly_le_of_submodule_lem.2.1))) (card_sum_le_lem_134 AlgClosureLoc2 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using matrixDef_390))) d0
    have MatrixLinearNs996 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => complex_analytic_eq_lem_432 hp b G dp m ce kl sumZmodDef_10 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      complex_analytic_eq_lem_432 hp b G dp m ce kl sumZmodDef_10 ty.1.choose_spec.2.1.1 (fun _ => combinatorics_graph_eq_of_matrix_sum_lem hp core_arithmetic_ne_zero_lem_70 b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m MatrixLinearNs996, (h ⟨U, t⟩ _ j (matrixDef_390.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨sp, F⟩)
      obtain ⟨δ₁, t₁, e⟩ := tensor_liouville_le_lem_2 (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m MatrixLinearNs996, (h ⟨U, t⟩ _ j (matrixDef_390.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, core_arithmetic_prop_lem_270 (l _) core_arithmetic_le_lem_6338 matrix_linear_le_lem_368 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end PureShimura.MatrixLinearNs832.MatrixLinearNs646
