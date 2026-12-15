import Proofs.MatrixLinear.AbMatrixLinearEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.Ab
open Matrix
open L (MatrixLinearNs2814 artinGaloisDef_1108 card_abs_eq_lem_4)
open PolynomialRingsNs1684 (CoreArithmeticNs3878 matrixMatrixDef_106)
open W (coreArithmeticDef_224 CoreArithmeticNs40 IsPolynomialRingsNeZeroPred)
open PolynomialRingsNs606 (ConvexMeasureCellNs8 IsSumExistsPred4 MatrixLinearNs1300 abelianHeightsDef_396 PolynomialRingsNs64 norm_ne_zero_of_deriv_inj_lem polynomialRingsDef_842 finrank_card_le_of_norm_lem IsInjSumExistsPred10 IsCardExistsPred118 IsPolynomialRingsExistsPred204)
open CombinatoricsGraphNs1064 (IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {M N d d' : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {a g : MatrixLinearNs1452 D.n} {γ : matrixLinearDef_768 D.n}
  {Ξ h_step_hyp_16826 : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {δ : MatrixLinearNs1452 D.n × MatrixLinearNs1452 D.n}
variable (cn : IsDiffAbsExistsPred)
include cn
variable (up : IsCardExistsPred118) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred204) {w r Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (E : CoreArithmeticNs40 D 3 w z Δ) (lv : ConvexMeasureCellNs8 D Γ M)
include up polynomial_rings_iff_lem_218 E lv
section
variable (n : D.ArtinGaloisNs1668 U x) (pr : D.finrankDef_12 U x < matrixLinearDef_510 D.L D.y₀) (dg : abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 3) U x d)
include n pr dg
end
omit E lv
theorem combinatorics_graph_eq_lem_3154 [PureShimuraBounds.T.Sc] (fx : PureShimura.PolynomialRingsNs606.T.IsInjSumExistsPred10) : PureShimura.CoreArithmeticNs2568.T.IsCardAbsExistsPred6 := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | MatrixLinearNs996
  · exact matrix_linear_eq_lem_12632 matrix_linear_le_lem_714 (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have core_arithmetic_ne_zero_lem_70 : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ SchemesCurvesNs450 (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) (D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.ConvexMeasureNs1540 (polynomialRingsDef_842 (matrixDef_2 (δ i))) (x i) ∧ abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 3) (polynomialRingsDef_842 (matrixDef_2 (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => matrixDef_2 (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨core_arithmetic_eq_lem_5852 (h1 _ g t).1, (h1 _ g t).2, v.1⟩, core_arithmetic_eq_lem_5852 (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (core_arithmetic_le_lem_6248 (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, IsSumExistsPred4 D Γ {y | ∃ δ, SchemesCurvesNs450 δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ coreArithmeticDef_224 g⁻¹.1 '' D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := abs_sum_le_of_matrix_det_lem cn m MatrixLinearNs996
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, SchemesCurvesNs450 δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (core_arithmetic_eq_lem_5852 (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (core_arithmetic_eq_lem_5852 (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine matrix_linear_eq_lem_12632 (card_abs_exists_lem_20 ((t ×ˢ t).filter fun δ => SchemesCurvesNs450 δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ coreArithmeticDef_224 g⁻¹.1 '' D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have norm_sum_eq_lem_28 := L.abelian_heights_eq_lem_404 (d2 0).1
    refine matrix_linear_eq_lem_12632 (core_arithmetic_prop_lem_3652 cn up polynomial_rings_iff_lem_218 E lv norm_sum_eq_lem_28 (artin_galois_exists_of_abs_lem E.pos.1 (core_arithmetic_eq_lem_5852 (h1 _ _ u₀).1) (h _ _ u₀).2.1 norm_sum_eq_lem_28 fun _ a => convex_measure_iff_lem_118.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨core_arithmetic_eq_lem_5852 (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ core_arithmetic_ne_zero_lem_70 (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := v.2.ge ((submodule_iff_lem_142 f).2 ⟨m, f⟩)
    have := ((submodule_iff_lem_142 f).1 core_arithmetic_le_lem_1694).2.val_lt_lem_128 (submoduleZmodDef_2 γ)
    rw [matrix_linear_eq_lem_8148, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ SchemesCurvesNs450 δ x ∧ (𝒢 δ).Nonempty) ∧
      abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) (D.submoduleAbsDef (polynomialRingsDef_842 (matrixDef_2 δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 core_arithmetic_le_lem_5742 using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (IsPolynomialRingsEqPred490 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((core_arithmetic_le_lem_5742 _ (v i)).symm.trans (e.trans (core_arithmetic_le_lem_5742 _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((polynomial_rings_iff_lem_218 D).1 _).IsAbelianHeightsLePred24 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((submodule_iff_lem_142 (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine matrix_linear_eq_lem_12632 (card_abs_exists_lem_20 fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : SchemesCurvesNs450 δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (core_arithmetic_le_lem_5742 _ v).le ⟨1, one_mem _, _, (submodule_iff_lem_142 (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _).symm⟩
  have := ((submodule_iff_lem_142 f).1 b).2.val_lt_lem_128 (submoduleZmodDef_2 γ)
  rw [matrix_linear_eq_lem_8148, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, core_arithmetic_le_lem_6248 (dvd_mul_right _ _) a, rfl⟩, _,
    (submodule_iff_lem_142 this).2 ⟨matrix_linear_eq_lem_8148 γ x ▸ polynomial_rings_mem_lem_578 a m, f.val_lt_lem_128 _⟩, by rw [_root_.mul_inv_rev, matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_7718]⟩
end PureShimura.CoreArithmeticNs2568.Ab
