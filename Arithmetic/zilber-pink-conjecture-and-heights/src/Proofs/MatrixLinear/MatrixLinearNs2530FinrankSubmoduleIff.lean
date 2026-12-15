import Proofs.CoreArithmetic.RCoreArithmetic2060
import Proofs.MatrixLinear.MatrixLinearNs494ExpLtPrime
import Proofs.MatrixLinear.MatrixLinearNs2530MvpolyPolyMvpoly
import Proofs.PolynomialRings.PolynomialRingsNs1260PolynomialRings260
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs296DetEq294
import Proofs.MatrixLinear.GSubmodule176
import Proofs.MatrixLinear.ZMatrixCardAbs

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.MatrixLinearNs2530
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs1216 PureShimura.MatrixLinearNs1216.Ab PureShimura.MatrixLinearNs806.MatrixLinearNs160
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 matrix_eq_lem_338 matrix_eq_lem_958 core_arithmetic_le_lem_288 matrix_linear_lt_of_matrix_lem_10 matrixLinearDef_486)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable {n : ℕ}
theorem finrank_submodule_iff_of_mvpoly_poly_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (κ : Type) [Fintype κ] (q : Fintype.card κ ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 2 submoduleAbsDef_18, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  have hc := PureShimuraBounds.H.witt_subspace_eq_of_mvpoly_poly_lem (K := (Fintype.card κ).factorial) le_rfl (Fintype.card κ)
  refine ⟨(Fintype.card κ).factorial + Fintype.card κ, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, linear_recurrence_eq_lem_228⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, schemesCurvesDef_408, h_mvpoly_poly_hyp_26⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact schemesCurvesDef_408 (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (h_mvpoly_poly_hyp_26 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert linear_recurrence_eq_lem_228.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem linear_recurrence_eq_lem_860 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (W K : CoreArithmeticNs1920 n ℤ) (q : n ≤ submoduleAbsDef_18) (hC : ∀ p : Fin n × Fin n, max ‖W p.1 p.2‖ ‖K p.1 p.2‖ ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18,
    ∀ (τ : Type) (x : τ → CoreArithmeticNs1920 n ℤ) (B : ℝ), 2 ≤ B → (∀ i, AbelianHeightsNs314 B (x i)) →
    (∀ u : CoreArithmeticNs1920 n ℚ, (∀ i, Commute (matrixMatrixDef_106 (x i)) u) → (∀ z, (∀ i, Commute (matrixMatrixDef_106 (x i)) z) → (u * (matrixMatrixDef_106 W * zᵀ * matrixMatrixDef_106 K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : CoreArithmeticNs1920 n ℤ), (∀ z, (∀ i, Commute (matrixMatrixDef_106 (x i)) (matrixMatrixDef_106 z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, CoreArithmeticNs1746 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  have q0 : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  replace q := (Fintype.card_fin n).trans_le q
  obtain ⟨c, witt_subspace_eq_lem_336, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 3) (finrank_submodule_iff_of_mvpoly_poly_lem (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418 (j := 1)) (Fin n × Fin n) (by
    rw [Fintype.card_prod]
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))
  obtain ⟨c₁, core_arithmetic_exists_lem_182, H⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (Fin n) submoduleAbsDef_18 abs_lt_lem_418 q)
  obtain ⟨a, matrix_linear_ne_zero_lem_334, ha⟩ : ∃ a ≤ PureShimuraBounds.A 2 submoduleAbsDef_18, ∀ B : ℝ, 2 ≤ B → 2 * Fintype.card (Fin n) * B ^ 1 ≤ B ^ a := ⟨2 * Fintype.card (Fin n) + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    PureShimuraBounds.H.witt_subspace_eq_of_mvpoly_poly_lem (by push_cast; exact le_rfl) _⟩
  obtain ⟨k, core_arithmetic_exists_lem_1208, hk⟩ : ∃ k ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, ∀ B : ℝ, 2 ≤ B → Fintype.card (Fin n) * Fintype.card (Fin n) * submoduleAbsDef_18 * submoduleAbsDef_18 * B ^ ((a + 2) * c₁) ≤ B ^ k :=
    ⟨Fintype.card (Fin n) * Fintype.card (Fin n) * submoduleAbsDef_18 * submoduleAbsDef_18 + (a + 2) * c₁, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    PureShimuraBounds.H.witt_subspace_eq_of_mvpoly_poly_lem (by push_cast; exact le_rfl) _⟩
  refine ⟨(k + a + 1) * c, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun τ x B hB hx nd => ?_⟩
  have mvpoly_poly_eq_lem_1986 := one_le_two.trans hB
  let S : Set (CoreArithmeticNs1920 n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, AbelianHeightsNs314 (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : AbelianHeightsNs314 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact artin_galois_le_lem_50 (matrix_eq_lem_338 (norm_le_lem_362 this (hx i)) (norm_le_lem_362 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : CoreArithmeticNs1920 n ℚ, (∀ s ∈ S, (u * matrixMatrixDef_106 s).trace = 0) ↔ ∀ i, Commute (matrixMatrixDef_106 (x i)) u := fun u => by
    have e : ∀ i a b, (u * matrixMatrixDef_106 (single a b 1 * x i - x i * single a b 1)).trace = (matrixMatrixDef_106 (x i) * u - u * matrixMatrixDef_106 (x i)) b a := fun i a b => by
      rw [← matrix_linear_eq_lem_12982, matrixMatrixDef_106, Matrix.map_sub _ Int.cast_sub, ← matrixMatrixDef_106, ← matrixMatrixDef_106, matrix_eq_lem_1324, matrix_eq_lem_1324, show matrixMatrixDef_106 (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have matrix_linear_le_lem_2338 := (H (Submodule.span ℚ (matrixMatrixDef_106 '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, log_sum_prod_exists_lem⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (matrixMatrixDef_106 (x i)) (matrixMatrixDef_106 z)) ∧ AbelianHeightsNs314 ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ mvpoly_poly_eq_lem_1986 (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (by omega))
    · exact (norm_le_lem_362 (norm_le_lem_362 (fun i j => (le_max_left _ _).trans (hC (i, j))) (matrix_eq_lem_958 (artin_galois_le_lem_50 h (MatrixLinearNs790.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * matrixMatrixDef_106 s).trace = 0 := fun s m => (matrix_linear_eq_lem_11430 _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : CoreArithmeticNs1920 n ℚ, (of (Function.curry u) * (matrixMatrixDef_106 W * zᵀ * matrixMatrixDef_106 K)).trace = ((matrixMatrixDef_106 K * of (Function.curry u) * matrixMatrixDef_106 W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 ?_ (matrix_linear_le_lem_2338 fun y hy => MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => log_sum_prod_exists_lem l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← matrix_linear_eq_lem_11430]
  · exact matrix_linear_eq_lem_12982 w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _
theorem matrix_linear_exists_lem_1494 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) {D : PolynomialRingsNs280} {R : ℕ} (z : PureShimuraBounds.H.CombinatoricsGraphNs140 D R) : ∃ c ≤ PureShimuraBounds.A 15 R, MixedShimuraBounds.R.coreArithmeticDef_2060 D c := by
  obtain ⟨c, q, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 15) (linear_recurrence_eq_lem_860 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 z.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 6)) (matrix_linear_mem_lem_2370 D.L ℤ).adjugate (matrix_linear_mem_lem_2370 D.L ℤ) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred z.sz.1) fun p =>
    max_le (le_trans (show |(((matrix_linear_mem_lem_2370 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| ≤ |(((matrix_linear_mem_lem_2370 D.L ℤ).det * (matrix_linear_mem_lem_2370 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| by
      rw [Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℝ) D.mem))))) ((PureShimuraBounds.H.G.submoduleDef_176 z).w _ _))
      ((PureShimuraBounds.H.G.submoduleDef_176 z).2.1 _ _))
  refine ⟨c, q, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := matrix_linear_eq_zero_lem_182 o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ matrixLinearDef_666 (matrix_linear_eq_lem_2192 x) ⊓ D.pp y ≤ matrixLinearDef_666 V ∧ ∀ U', D.Sub U' → matrixLinearDef_666 (matrix_linear_eq_lem_2192 x) ⊓ D.pp y ≤ matrixLinearDef_666 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ matrixLinearDef_666 (matrix_linear_eq_lem_2192 x) ⊓ D.pp y ≤ matrixLinearDef_666 U'}, submodule_mem_lem_366 fun _ => And.left, fun x a => submodule_iff_lem_170.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.CoreArithmeticNs236 V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ matrixLinearDef_666 V, a ∈ coreArithmeticDef_72 x := fun a m => matrix_iff_lem_120.1 (matrix_linear_iff_lem_238.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨matrix_iff_lem_120.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (core_arithmetic_le_lem_6338 D V y t.1).1
  obtain ⟨p, hp⟩ := submodule_exists_lem_24 d
  have δ0 : ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℝ) D.mem)
  have h_step_hyp_40694 : ∀ u z : CoreArithmeticNs1920 D.n ℝ, (u * (submoduleDef_244 (matrix_linear_mem_lem_2370 D.L ℤ).adjugate * zᵀ * submoduleDef_244 (matrix_linear_mem_lem_2370 D.L ℤ))).trace =
      (matrix_linear_mem_lem_2370 D.L ℤ).det * matrixLinearDef_486 (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ (matrix_linear_mem_lem_2370 D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (submoduleDef_244 (matrix_linear_mem_lem_2370 D.L ℤ).adjugate) det_eq_lem_170, show submoduleDef_244 _ * matrix_linear_mem_lem_2370 D.L ℝ = _ from (matrix_eq_lem_284 _ (matrix_linear_mem_lem_2370 D.L ℤ)).symm,
      adjugate_mul, show submoduleDef_244 (_ • 1) = _ • submoduleDef_244 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, matrix_eq_lem_2916, MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_eq_lem_1482]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have polynomialRingsDef_244 : submoduleMatrixMatrixDef_2 (core_arithmetic_eq_lem_20328 D (matrixMatrixDef_106 p * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) (matrixMatrixDef_106 v)) = core_arithmetic_eq_lem_20328 D (submoduleDef_244 p * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) (submoduleDef_244 v) := by
    rw [inv_eq_left_inv (show submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * matrix_linear_mem_lem_2370 D.L ℝ = 1 by
      rw [show matrix_linear_mem_lem_2370 D.L ℝ = submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) from (submodule_matrix_iff_lem_26 (matrix_linear_mem_lem_2370 D.L ℤ)).symm, ← matrix_eq_lem_2850, matrix_linear_eq_lem_6312, matrix_eq_lem_870]), ← submodule_matrix_iff_lem_26, ← submodule_matrix_iff_lem_26, ← matrix_eq_lem_2850]
    exact matrix_linear_eq_lem_2202 (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, log_sum_prod_exists_lem⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := matrix_linear_eq_lem_4560 (WittSubspaceNs26.matrix_mem_lem_114 o.1).1
    have f := sum_eq_lem_32 (δ := 1) ((nonsing_inv_mul _ det_eq_lem_170).trans (one_smul _ _).symm) o.1 (submoduleMatrixMatrixDef_2 u) (submoduleMatrixMatrixDef_2 u)
    have q := matrix_linear_prop_lem_1830 k (fun i => matrix_linear_mem_lem_1356 o.1 st (submodule_mem_lem_328 ⟨i, rfl⟩)) (matrix_linear_eq_lem_3062 a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (matrix_linear_lt_of_matrix_lem_10 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1).inv (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((h_step_hyp_40694 _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (matrix_linear_eq_lem_4056 q ψ))))
    rw [← transpose_map, ← matrix_eq_lem_902, ← matrix_eq_lem_2338, ← matrix_eq_lem_902, submodule_matrix_iff_lem_26, submodule_matrix_iff_lem_26]
    exact map_sum ψ _ _
  generalize hC : core_arithmetic_eq_lem_20328 D (matrixMatrixDef_106 p * (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) (matrixMatrixDef_106 v) = C at polynomialRingsDef_244
  obtain ⟨r, w, e⟩ := MatrixLinearNs812.deriv_val_exists_of_mvpoly_poly_lem fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (nat_deg_exists_lem_2 hp t.1 (polynomialRingsDef_244.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have primeSpectrumIdealPrimeSpectrumDef_10 : matrixMatrixDef_106 (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, primeSpectrumIdealPrimeSpectrumDef_10.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((log_sum_prod_exists_lem l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => matrix_zmod_eq_zero_lem_2 (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← card_abs_le_lem_106, show MatrixLinearNs2372.matrixMatrixDef_80 _ = _ from matrix_eq_lem_284 _ _, matrix_eq_lem_284, matrix_eq_lem_284, show submoduleDef_244 zᵀ = (submoduleDef_244 z)ᵀ from rfl, h_step_hyp_40694, ← submodule_matrix_iff_lem_26 (of _), primeSpectrumIdealPrimeSpectrumDef_10,
    show submoduleMatrixMatrixDef_2 (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • submoduleMatrixMatrixDef_2 C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, polynomialRingsDef_244,
    matrix_linear_eq_zero_lem_1342 hp fun a m => h5 a m _ (submodule_matrix_iff_lem_26 z ▸ matrix_linear_eq_lem_3062 q), smul_zero, mul_zero, Int.cast_zero]
end MixedShimura.MatrixLinearNs2530
namespace PureShimura.MatrixLinearNs1216.MatrixLinearNs494
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.MatrixLinearNs1216.Ab
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974 submodule_iff_lem_134)
open PureShimura.MatrixLinearNs806 (matrixLinearDef_916)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (submodule_iff_lem_46 matrix_iff_lem_144)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 matrix_lt_lem_32)
open MixedShimura (IsSumExistsPred54)
def coreArithmeticDef_508 (D : PolynomialRingsNs280) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsPrimeExistsPred86 => h D
def matrixLinearDef_1270 (D : PolynomialRingsNs280) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : F.CanonicalHeights ∧ IsLinIndepExistsPred20 ∧ MixedShimura.IsPrimeIffPred24 => MatrixLinearStruct64 h.1 h.2.1 h.2.2 D
def matrixLinearDef_342 (D : PolynomialRingsNs280) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : F.MatrixLinearNs2856 ∧ F.PolynomialRingsNs1912 ∧ CardStruct106 => matrix_linear_le_lem_1546 h.1 h.2.1 h.2.2 D
variable {D : PolynomialRingsNs280} {c c₁ c₂ : ℕ}
theorem matrix_linear_eq_lem_4422 (lv : F.CanonicalHeights) (artin_galois_le_of_submodule_sum_lem : PureShimuraBounds.H.coreArithmeticDef_2042 D c₁) (cg : MixedShimuraBounds.R.coreArithmeticDef_2060 D c₂) : matrixLinearDef_1270 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  refine fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh h_step_hyp_1910 hn hp st core_arithmetic_iff_lem_206 complexAnalyticDef_134 ne => ?_
  obtain ⟨b, n, w, -, hw, -, sp⟩ := artin_galois_le_of_submodule_sum_lem H σ σ' A y B hB hy sh h_step_hyp_1910
  obtain ⟨sub, e⟩ := matrix_linear_eq_of_mvpoly_poly_lem hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (matrix_linear_exists_lem_1464 hB _)) (fun i => artin_galois_le_lem_50 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (sumDef lv F hs core_arithmetic_iff_lem_206 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => matrix_linear_iff_lem_452 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (submodule_mem_lem_328 (sub ⟨i, rfl⟩))⟩)) complexAnalyticDef_134 ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem matrix_linear_eq_lem_10086 (lv : F.CanonicalHeights) (eq : IsComplexAnalyticExistsPred14) (un : MatrixStruct100) (rr : matrixLinearDef_1270 D c) : coreArithmeticDef_508 D c := by
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh core_arithmetic_le_lem_4224 => ⟨fun h_step_hyp_1910 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := matrix_linear_mem_lem_2184 (ρ := ρ) gen
    have artin_galois_le_lem_2234 : Stab (complexAnalyticDef_62 b b) (IsMatrixLinearMemPred80 ρ A) := matrix_linear_mem_of_submodule_lem_68 _ _ (matrix_linear_mem_lem_544
      (by rw [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => cont_abs_mem_lem_2 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := (rr G _ ρ 𝒯 F s hs _ _ (IsAbsExistsPred358 ρ A) 1 B U N v (s true - s false) hB (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_hyp_1910 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => core_arithmetic_eq_zero_lem_842 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (artin_galois_le_lem_2234 y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)
        rwa [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, ← matrix_linear_eq_lem_7996, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, matrix_linear_eq_zero_lem_986, sub_zero] at k)).symm).resolve_left core_arithmetic_le_lem_4224
    exact ⟨w, m, m0, m1, log_sum_prod_exists_lem, fun l q hl => abelian_heights_eq_lem_2914 l q (matrix_linear_mem_lem_1950 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : MatrixLinearNs92 (ρ false) (ρ false) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => matrix_linear_mem_lem_1312 (top γ)
    have val_lt_lem_128 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have matrixLinearDef_1370 : Stab (complexAnalyticDef_62 (s false) (s false)) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A (ρ false T).1.1) := matrix_linear_mem_of_submodule_lem_68 _ _ fun z hz => by
      obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := F.split
      rw [← core_arithmetic_eq_zero_lem_842 _ _ Z Z]
      refine add_mem (matrix_linear_ne_zero_lem_38 _ st s hs _ (submodule_mem_lem_328 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := matrix_linear_eq_lem_1678 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [matrix_linear_mem_lem_1776] at this
      simp only [val_lt_lem_128]
      rw [core_arithmetic_eq_lem_20202, congrArg (· * submoduleDef_244 _) this, mul_assoc, IsSubmoduleAbsExistsPred2, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - arithmeticAction (ρ false T).1 (s false)) hB hT sh sh hn hp matrixLinearDef_1370 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left core_arithmetic_le_lem_4224).imp fun w ⟨m, m0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ =>
        ⟨m, m0, m1, log_sum_prod_exists_lem, fun l q hl => abelian_heights_eq_lem_2914 l q ?_⟩
    · have m' : Commute (submoduleDef_244 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ matrixLinearDef_426 z from h _ (submodule_mem_lem_328 matrix_linear_le_lem_1484))
      have := (h _ (matrixLinearDef_1370 _ (submodule_mem_lem_328 matrix_linear_le_lem_1484))).mul_left m'
      rw [core_arithmetic_eq_lem_20202, sub_mul, mul_assoc (ad D.L ℝ _), polynomial_rings_eq_lem, mul_one, ← matrix_linear_eq_lem_1678 lv, ← matrix_linear_eq_lem_7996] at this
      exact this
    · rw [mulVec_sub, matrix_linear_eq_zero_lem_986, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (polynomial_rings_eq_lem_90 lv _) hn.1)).1 k
      have tensorPower : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (WittSubspaceNs26.core_arithmetic_eq_lem_248 _).symm
        | succ k ih => rw [pow_succ, WittSubspaceNs26.core_arithmetic_eq_lem_24950, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (tensorPower k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [val_lt_lem_128] using hl γ
theorem matrix_linear_eq_lem_9648 (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (polyIdealPrimeDef : PureShimuraBounds.H.G.coreArithmeticDef_2090 D c) : matrixLinearDef_342 D (2 * c) := by
  refine fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, linear_recurrence_eq_lem_500, ne, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_844, matrix_linear_prop_lem_2132, z⟩ ha' hd hN hn => ?_
  have matrix_linear_eq_lem_6810 : ∀ {U y}, D.ArtinGaloisNs1668 U y → D.ConvexMeasureNs1540 (matrixLinearDef_916 D U U) y := fun o => ⟨o.1, matrix_linear_le_lem_190, matrix_linear_iff_lem_1152.2 o.2.2⟩
  have pf := ((val_fld_3346 D V _).2 linear_recurrence_eq_lem_500).2.1
  have m1 : V ≤ D.submoduleDef_14 (s false) := linear_recurrence_eq_lem_500.2 _ (matrix_linear_eq_lem_13516 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    matrix_linear_iff_lem_1152.2 ((matrix_linear_iff_lem_208 p (abelian_heights_eq_lem_404 ha.1) _).1 (z a m))).trans (tot_deg_ne_zero_lem_2 ha.1 ha.2))
  have o' := abelian_heights_eq_lem_404 ha'.1
  have m0 := (((val_fld_3436 D U' _ o').2.1 _ (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_6810 o')) fun _ m => ⟨m.1, submodule_iff_lem_134 (fun a q => submodule_iff_lem_46.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tot_deg_ne_zero_lem_2 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (matrix_linear_eq_lem_6810 hn).2.2 (matrix_linear_eq_lem_6810 o').2.2⟩
  have log_sum_prod_exists_lem : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have abelian_heights_eq_lem_2914 : D.submoduleDef_14 (τ false) ≤ matrixLinearDef_916 D W W := sInf_le (matrix_linear_eq_lem_6810 (matrix_linear_prop_lem_2132 τ hτ)).2
  obtain ⟨M, n1, polynomial_rings_not_lem_24⟩ := polyIdealPrimeDef U' V _ N' hn linear_recurrence_eq_lem_500.1 log_sum_prod_exists_lem (fun z q => submodule_mem_lem_280 pf le_rfl fun a h => matrix_linear_le_lem_2152 linear_recurrence_eq_lem_500 (matrix_linear_prop_lem_2132 s hs) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844
    (submodule_mem_lem_280 pf linear_recurrence_eq_lem_486 (fun a h => abelian_heights_eq_lem_2914 (ha'.2 z q a (log_sum_prod_exists_lem h))) a h)) pf hd
  refine ⟨V, M, ne, linear_recurrence_eq_lem_500, m1, polynomial_rings_not_lem_24, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura.MatrixLinearNs1216.MatrixLinearNs494
namespace PureShimura.MatrixLinearNs1216.MatrixLinearNs494
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 prime_dvd_of_exp_lem)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (core_arithmetic_prop_lem_3116 exp_exists_lem)
open MixedShimura (IsSumExistsPred54)
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
def matrixLinearDef_860 (D : PolynomialRingsNs280) (c₀ : ℕ) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : F.MatrixLinearNs2856 ∧ F.PolynomialRingsNs1912 ∧ CardStruct106 ∧ IsComplexAnalyticExistsPred14 ∧ IsMvpolyPolyMemPred ∧ IsPolynomialRingsIffPred ∧ IsLinIndepExistsPred20 ∧ IsPrimeExistsPred86 ∧ MatrixLinearNs1840 =>
  mvpoly_poly_eq_lem h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 D c₀
variable {D : PolynomialRingsNs280} {c₀ c₁ c₂ c₃ c₄ h_step_hyp_20200 c1 c2 : ℕ}
theorem artin_galois_prop_of_abs_lem_4 (lin_indep_exists_lem : IsMvpolyPolyMemPred) (matrix_linear_le_lem_506 : PureShimuraBounds.H.coreArithmeticDef_678 D c₁) (matrix_linear_eq_lem_13658 : coreArithmeticDef_508 D c₂) (fin : polynomialRingsDef_260 D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : matrixLinearDef_342 D c₄) (mvpolyPolySuppDef_90 : PureShimuraBounds.H.coreArithmeticDef_2390 D c₀ h_step_hyp_20200) : matrixLinearDef_860 D c₀ (c₃ + (h_step_hyp_20200 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp matrix_linear_le_lem_2338 => ?_
  have G := P.tac_step_4 lin_indep_exists_lem
  have hY := P.two
  have ms := complex_analytic_mem_lem_110 (R := R) P.polynomial_rings_iff_lem_290.1 hs
  have core_arithmetic_le_lem_4224 : ¬ ArtinGaloisNs842 (complexAnalyticDef_130 R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := mvpolyPolySuppDef_90 g R Γ _ A a Y G hb
    refine matrix_linear_le_lem_2338 (core_arithmetic_le_lem_6308 ?_ (en _ _ (hY.trans (matrix_linear_exists_lem_1464 hY h_step_hyp_20200)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_step_hyp_20200.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := exp_exists_lem hY
  have l1 := matrix_linear_exists_lem_1464 e0 c₁
  have sqrtNormIntegralDef := l1.trans (matrix_linear_exists_lem_1464 (e0.trans l1) c₁)
  have core_arithmetic_le_lem_1308 := sqrtNormIntegralDef.trans (matrix_linear_exists_lem_1464 (e0.trans sqrtNormIntegralDef) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((matrix_linear_le_lem_506 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have IsMvpolyPolyCardExistsPred10 := fun j (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) q n => ((sz _ (m0 j) _ (polynomial_rings_mem_lem_578 γ (m0 j)) q _ sqrtNormIntegralDef n).2 _ γ.2 rfl).imp (combinatorics_graph_le_lem_406 · (up sqrtNormIntegralDef))
    (combinatorics_graph_le_lem_406 · (up sqrtNormIntegralDef))
  have s0 : PolynomialRingsNs1658 (core_arithmetic_le_lem_14 R Γ false) A _ := fun γ m => IsMvpolyPolyCardExistsPred10 false _ (P.eq γ m false) (hb.trans sqrtNormIntegralDef)
  obtain ⟨r1, r2⟩ := matrix_linear_eq_lem_13658 Γ _ _ A _ G.lin_indep_exists_lem G.gen (e0.trans core_arithmetic_le_lem_1308) _ ms U N v (L.abelian_heights_eq_lem_404 ha.1) hp s0 core_arithmetic_le_lem_4224
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_step_hyp_20200 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b coreArithmeticDef_2492 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : PolynomialRingsNs1658 (core_arithmetic_le_lem_14 R Γ true) A _ := fun γ m => IsMvpolyPolyCardExistsPred10 true _ (P.eq γ m true) ((sz _ (coreArithmeticDef_2492.2 true) _ (m0 true) (matrix_linear_le_lem_556 (q true)) _ l1
      ((sz _ (m0 false) _ (coreArithmeticDef_2492.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := r1 s1 ⟨b, coreArithmeticDef_2492⟩ ne
    refine exp_lt_of_prime_lem_2 w (fun l p k => core_arithmetic_prop_lem_1202 (G := Γ) linear_recurrence_eq_lem_476 _ (linear_recurrence_eq_lem_320 l p) fun u z v' => core_arithmetic_prop_lem_3116 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.lin_indep_exists_lem.four true) (G.lin_indep_exists_lem.four false) hY (e0.trans core_arithmetic_le_lem_1308) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans core_arithmetic_le_lem_1308)) s1 s0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)
    obtain rfl : matrix_linear_exists_lem_470 l u = v' := by simpa using a 1
    exact a
  · have matrixLinearDef_164 := (IsMvpolyPolyCardExistsPred10 false _ q (hb.trans sqrtNormIntegralDef)).1
    obtain ⟨u, m, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := r2 T matrixLinearDef_164 ne
    exact exp_lt_of_prime_lem_2 w (fun l p k => core_arithmetic_prop_lem_1202 (G := Γ) linear_recurrence_eq_lem_476 _ (linear_recurrence_eq_lem_320 l p) fun u z => core_arithmetic_prop_lem_3116 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.lin_indep_exists_lem.four false) (G.lin_indep_exists_lem.four false) hY (e0.trans core_arithmetic_le_lem_1308) matrixLinearDef_164 s0 s0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)
theorem matrix_linear_eq_lem_13524 (lv : F.CanonicalHeights) (h1 : polynomialRingsDef_114 D c₀ c1) (h2 : matrixLinearDef_860 D c₀ c2) (d : Type) [Fintype d] : MixedShimuraBounds.R.coreArithmeticDef_2524 D c₀ d ((c1 + 2) * c2 + 5) := by
  refine fun g R e _ X h S Γ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 => ?_
  obtain ⟨r, y, n, β, convex_measure_exists_lem_240, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7
  refine ⟨r, y, n, β, convex_measure_exists_lem_240, T, hP, fun s hs U N v K κ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => or_iff_not_imp_left.2 fun polynomial_rings_eq_of_mvpoly_poly_lem_560 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have val_fld_3716 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ val_fld_3716 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ val_fld_3716 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.matrix_linear_eq_lem_120 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (matrix_linear_iff_lem_200 α mvpoly_poly_eq_lem_1986)
    (Ab.matrix_linear_eq_lem_64 (polynomial_rings_eq_lem_90 α) polynomial_rings_eq_lem_4406) fun k => polynomial_rings_eq_of_mvpoly_poly_lem_560 (core_arithmetic_le_lem_6308 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (matrix_linear_eq_lem_4446 α.1 (R.pt false s.2.1) ▸ complex_analytic_eq_lem_882 α⁻¹ k))
  have artin_galois_le_lem_2990 : ∀ i z, arithmeticAction (α * (κ i)⁻¹).1 (arithmeticAction (κ i).1 z) = arithmeticAction α.1 z := fun i z => (core_arithmetic_eq_lem_24950 _ _ _).trans (congrArg _ (matrix_linear_eq_lem_4446 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, MatrixLinearNs2764 ((X ^ c1 + K) ^ c2) fun l => (∃ b, MatrixLinearNs2860 D (fun u => R.pt false (β i u).1) b ∧
      MatrixLinearNs2860 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) →
      MatrixLinearOneNs2 {w | IsSumExistsPred54 D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', ArtinGaloisClosureNs K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l w) v' (κ i) (T i) γ true := fun i => by
    refine MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ⟨b, l1, sqrtNormIntegralDef⟩ => MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ne => MatrixLinearNs2764.mono le_rfl (fun l => abs_prop_lem_50 α fun w k v' => ?_)
      ((H i).1 (arithmeticAction α.1 b) ?_ ?_ fun z => ne ?_)
    · refine core_arithmetic_prop_lem_3116 (fun γ q => ?_) cc (k (matrix_linear_exists_lem_470 l (α * (κ i)⁻¹).1.1 * v' * matrix_linear_exists_lem_470 l (α * (κ i)⁻¹).1⁻¹.1))
      have := polynomial_rings_eq_of_zmod_lem l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_linear_le_lem_368 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, Continuous (arithmeticAction γ.1) := fun γ => (L.artinGaloisDef_1108 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.matrix_linear_le_of_matrix_lem_2 i).2 (t * I) (by simpa [MatrixLinearNs4] using ht), rfl⟩), fun _ => polynomial_rings_mem_lem_578 α l1.1⟩
      cases j
      · exact ((matrix_linear_le_lem_368 α).tendsto _).comp l1.2
      · have := ((matrix_linear_le_lem_368 (α * (κ i)⁻¹)).tendsto _).comp sqrtNormIntegralDef.2
        rw [artin_galois_le_lem_2990] at this
        exact this
    · rintro (_ | _)
      · exact complex_analytic_eq_lem_864 α ((hE i false).2 b l1)
      · have := complex_analytic_eq_lem_864 (α * (κ i)⁻¹) ((hE i true).2 _ sqrtNormIntegralDef)
        rw [artin_galois_le_lem_2990] at this
        exact this
    · exact (matrix_linear_eq_lem_4446 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (artin_galois_le_lem_2990 i _).symm)).trans (matrix_linear_eq_lem_4446 _ _))
  have A2 : ∀ i, MatrixLinearNs2764 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → MatrixLinearOneNs2 {w | IsSumExistsPred54 D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', ArtinGaloisClosureNs K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l w) v' (κ i) (T i) γ false := fun i => by
    refine MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ne => MatrixLinearNs2764.mono le_rfl (fun l => abs_prop_lem_50 α fun w k _ => core_arithmetic_prop_lem_3116 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (complex_analytic_eq_lem_398 α _ _)).mpr (complex_analytic_eq_lem_864 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := polynomial_rings_eq_of_zmod_lem l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← matrix_eq_lem_990 l α.1.1, ← matrix_eq_lem_990 l (α.1.1 * w)] at this
    exact this
  refine exp_lt_of_prime_lem_2 ?_ (fun l p k => ?_) (exp_lt_lem_28 (n + n) (prime_dvd_of_exp_lem _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ val_fld_3716 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have matrix_linear_eq_lem_9940 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) val_fld_3716))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := artin_galois_exists_lem_6 (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => abs_eq_lem_962 fun a => abs_eq_lem_962 ((k.2 i).1 a), fun i => abs_eq_lem_962 (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩
theorem matrix_linear_prop_lem_1296 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (core_arithmetic_eq_lem_7086 : ComplexAnalyticNs6.MatrixZmodStruct) (bp : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred212) (two : MatrixLinearNs2372.ComplexAnalyticNs108.IsExpNcardExistsPred2) (ind : MatrixLinearNs2372.ComplexAnalyticNs108.ComplexAnalyticStruct)
    (lin_indep_exists_lem : IsMvpolyPolyMemPred) (g1 : PureShimuraBounds.H.CoreArithmeticNs3954) : MixedShimuraBounds.R.IsMvpolyPolyIdealExistsPred54 := fun D R c₀ d _ z convexMeasureDef_642 => by
  have abs_lt_lem_418 := z.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨⟨_, l1, eq⟩, ⟨_, sqrtNormIntegralDef, artin_galois_le_of_submodule_sum_lem⟩, ⟨_, core_arithmetic_le_lem_1308, gp⟩, -, -, ⟨_, core_arithmetic_le_lem_4034, ch⟩, _, core_arithmetic_le_lem_1406, mvpolyPolySuppDef_90⟩ := g1 D R c₀ z convexMeasureDef_642
  obtain ⟨_, core_arithmetic_le_lem_2090, cg⟩ := MixedShimura.MatrixLinearNs2530.matrix_linear_exists_lem_1494 core_arithmetic_le_lem_6338 z
  obtain ⟨_, h_dvd_hyp_108, bp⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (bp R abs_lt_lem_418)
  obtain ⟨_, val_fld_5530, two⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (two R abs_lt_lem_418)
  obtain ⟨_, complex_analytic_eq_lem_634, us⟩ := z.us
  have h_log_hyp_512 := PureShimuraBounds.ArtinGaloisNs2270.det_le_lem_40 abs_lt_lem_418 z.sz
  have h_le_hyp_5838 := z.sz.1
  refine ⟨_, ?_, matrix_linear_eq_lem_13524 lv (complex_analytic_eq_lem_924 core_arithmetic_eq_lem_7086 ind bp (polynomial_rings_eq_lem_854 two) ch (polynomial_rings_eq_lem_254 us) (polynomial_rings_eq_lem_4034 us) (polynomial_rings_le_lem_1454 _ _ _))
    (artin_galois_prop_of_abs_lem_4 lin_indep_exists_lem eq (matrix_linear_eq_lem_10086 lv matrix_linear_le_lem_506 core_arithmetic_eq_lem_12564 (matrix_linear_eq_lem_4422 lv artin_galois_le_of_submodule_sum_lem cg)) (exp_le_lem_374 artin_galois_le_of_submodule_sum_lem gp) (matrix_linear_eq_lem_9648 val_fld_3436 val_fld_3346 (CombinatoricsGraphNs296.det_eq_lem_294 D)) mvpolyPolySuppDef_90) d⟩
  clear eq artin_galois_le_of_submodule_sum_lem gp cg ch mvpolyPolySuppDef_90 bp two us
  exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
end PureShimura.MatrixLinearNs1216.MatrixLinearNs494
