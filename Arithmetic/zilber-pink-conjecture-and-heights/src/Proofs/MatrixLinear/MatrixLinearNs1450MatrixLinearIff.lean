import Proofs.LinearRecurrence.BAbsLe1792
import Proofs.MatrixLinear.PolynomialRingsNs1072MatrixLinearEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
open MatrixLinearNs790 (matrixMatrixDef_106)
theorem matrix_linear_iff_lem_112 {n c : ℕ} (H : ∀ (W : MatrixLinearNs1520 n) X, CutOutInWeight W X → MatrixLinearNs1724 W ((X + 2) ^ c)) : ∀ (V : MatrixLinearNs1520 n) X, MatrixLinearNs1724 V X → CutOutInWeight V ((X + 2) ^ c) := by
  intro V X h
  have m : ∀ w, w ∈ ⨅ x ∈ V, sum_eq_lem_42 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | submoduleDef_248 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (propIndicator (W := sum_eq_lem_42 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (submoduleDef_248 a ∈ ⨅ x ∈ V, sum_eq_lem_42 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (propIndicator (W := sum_eq_lem_42 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
end PureShimura.MatrixLinearNs806.MatrixLinearNs1450
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
attribute [local irreducible] PureShimuraBounds.A
set_option maxSynthPendingDepth 3
variable {D : PolynomialRingsNs280}
theorem abs_le_lem_1932 {n s : ℕ} {M : CoreArithmeticNs1920 n ℝ} (h : ∀ i j, |M i j| ≤ s) (u x : IsPolynomialRingsEqPred490 n ℝ) : ‖toBilin' M u x‖ ≤ (n * (n * s) : ℕ) * ‖u‖ * ‖x‖ := by
  have a : ∀ (f g : Fin n → ℝ) (a b : ℝ), (∀ i, |f i| ≤ a) → (∀ i, |g i| ≤ b) → |f ⬝ᵥ g| ≤ n * (a * b) := fun f g a b p q =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans_eq (by simp))
  rw [toBilin'_apply', Real.norm_eq_abs]
  exact (a u (M *ᵥ x) ‖u‖ _ (fun i => norm_le_pi_norm u i) fun i => a (M i) x s ‖x‖ (h i) fun j => norm_le_pi_norm x j).trans_eq
    (by push_cast; ring)
open Polynomial in
theorem matrix_linear_exists_lem_1108 (ke : PureShimuraBounds.PolynomialRingsNs78.IsFinrankLePred12) {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (sz : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) (t₀ : IsPolynomialRingsEqPred490 D.n ℤ) (ht : ∀ i, |t₀ i| ≤ submoduleAbsDef_18) :
    ∃ c ≤ PureShimuraBounds.A 35 submoduleAbsDef_18, ∀ V y (B : ℕ), D.ArtinGaloisNs1668 V y → MatrixLinearNs1724 V B → ∃ (l : ℤ) (w : IsPolynomialRingsEqPred490 D.n ℤ), 0 < l ∧ submoduleDef_248 w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • submoduleDef_248 t₀ - submoduleDef_248 w) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  have hn := sz.1
  obtain ⟨a, _, ha⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (ke (D.n + 1) (PureShimuraBounds.A 1 submoduleAbsDef_18) (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)) (i := 21)
  obtain ⟨b, _, hb⟩ := ke D.n submoduleAbsDef_18 abs_lt_lem_418 hn
  replace hb := matrix_linear_iff_lem_112 hb
  obtain ⟨K, _, hK⟩ : ∃ K ≤ PureShimuraBounds.A 3 submoduleAbsDef_18, ∀ p : Fin D.n × Fin D.n, max (matrix_linear_mem_lem_2370 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs ≤ K :=
    (PureShimuraBounds.PolynomialRingsNs78.B.abs_le_lem_1792 abs_lt_lem_418 sz).elim fun _ k => ⟨_, le_rfl, fun p => max_le ((k.2 p).trans k.1)
      (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ht _))))⟩
  have K1 : ∀ i j, |matrix_linear_mem_lem_2370 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H', H⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : MatrixLinearNs1520 (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • submoduleDef_248 t₀ - p ∘ Fin.succ) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (sum_eq_lem_42 (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (submoduleDef_248 t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x) (p 0 • submoduleDef_248 t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : IsPolynomialRingsEqPred490 (D.n + 1) ℚ) (r : ℤ) (s : IsPolynomialRingsEqPred490 D.n ℤ), p ⬝ᵥ submoduleDef_248 (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ submoduleDef_248 s :=
    fun p r s => Fin.sum_univ_succ _
  have matrix_linear_eq_lem_8260 : ∀ {n} (u : IsPolynomialRingsEqPred490 n ℤ), submoduleDef_248 (-u) = -submoduleDef_248 u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : IsPolynomialRingsEqPred490 (D.n + 1) ℚ) (s : IsPolynomialRingsEqPred490 D.n ℤ), p ⬝ᵥ submoduleDef_248 (Fin.cons (t₀ ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ s) (-(matrix_linear_mem_lem_2370 D.L ℤ *ᵥ s))) =
      (p 0 • submoduleDef_248 t₀ - p ∘ Fin.succ) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ submoduleDef_248 s := fun p s => by
    have matrix_le_lem_204 : matrix_linear_mem_lem_2370 D.L ℚ *ᵥ submoduleDef_248 s = submoduleDef_248 (matrix_linear_mem_lem_2370 D.L ℤ *ᵥ s) := (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm
    have det_le_lem_16 : ∀ u : IsPolynomialRingsEqPred490 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = submoduleDef_248 t₀ ⬝ᵥ submoduleDef_248 u := fun u => by simp [dotProduct, submoduleDef_248]
    rw [e0, matrix_le_lem_204, det_le_lem_16, matrix_linear_eq_lem_8260, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have matrix_linear_eq_lem_2540 := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ s) (-(matrix_linear_mem_lem_2370 D.L ℤ *ᵥ s))) '' {a | submoduleDef_248 a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(matrix_linear_mem_lem_2370 D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => IsMvpolyPolyCardExistsPred10 (K1 i) q.2
      exact Fin.cases ((IsMvpolyPolyCardExistsPred10 K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      propIndicator (W := (sum_eq_lem_42 (p 0 • submoduleDef_248 t₀ - p ∘ Fin.succ)).comap (matrix_linear_mem_lem_2370 D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, MatrixLinearNs996, d⟩, -⟩ := core_arithmetic_le_lem_6338 D V y h
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := d t₀
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ : ∃ p : IsPolynomialRingsEqPred490 (D.n + 1) ℤ, submoduleDef_248 p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 MatrixLinearNs996.ne' : (N : ℚ) ≠ 0) (propIndicator (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) matrix_linear_eq_lem_2540
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (submoduleDef_248 u))).2 ⟨u1, core_arithmetic_eq_lem_20322⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [matrix_linear_eq_lem_8260]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 core_arithmetic_ne_zero_lem_70)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) core_arithmetic_ne_zero_lem_70))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩
end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
attribute [local irreducible] PureShimuraBounds.A
set_option maxSynthPendingDepth 3
open Polynomial in
theorem matrix_linear_eq_lem_11246 : PureShimuraBounds.PolynomialRingsNs78.IsCoreArithmeticEqPred358 := fun ke D submoduleAbsDef_18 abs_lt_lem_418 sz pt => by
  obtain ⟨t₀, ht, h0⟩ := pt
  replace h0 : ∀ x ∈ D.X, ‖x‖ ≤ -matrixLinearDef_2 D (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t₀)) x := h0
  have hn := sz.1
  obtain ⟨c₁, _, pj⟩ := matrix_linear_exists_lem_1108 ke abs_lt_lem_418 sz t₀ ht
  obtain ⟨s₀, _, hs⟩ := PureShimuraBounds.PolynomialRingsNs78.B.abs_le_lem_1792 abs_lt_lem_418 sz
  obtain ⟨K, _, hA⟩ : ∃ K ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, ∀ u x, ‖toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) u x‖ ≤ (K : ℝ) * ‖u‖ * ‖x‖ := ⟨D.n * (D.n * s₀), by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    abs_le_lem_1932 fun i j => by
      rw [show matrix_linear_mem_lem_2370 D.L ℝ i j = (matrix_linear_mem_lem_2370 D.L ℤ i j : ℤ) by simp [matrix_linear_mem_lem_2370], ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs (i, j)⟩
  have hK := le_refl (K : ℝ)
  obtain ⟨c, H', H⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun V y B κ P h sp coeffDef_30 ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace coeffDef_30 := coeffDef_30.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp coeffDef_30 ⊢
  obtain ⟨l, w, convexMeasureDef_642, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := pj V y Y h sp
  obtain ⟨m, g, mvpolyPolySumDef_62, g1, -, g2⟩ := matrix_linear_eq_of_mvpoly_poly_lem (fun a => submoduleDef_248 a ∈ V ∧ ∀ i, |a i| ≤ Y) (propIndicator sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← IsConvexMeasureExistsPred82] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) abelianHeightsDef_260)))
  obtain ⟨ν, n1, polynomial_rings_not_lem_24⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • submoduleDef_248 w + ∑ l, (ν l : ℚ) • submoduleDef_248 (g l)) P ≠ 0 := by
    by_contra! z
    have := sum_eq_zero_of_mvpoly_poly_lem_30 _ _ coeffDef_30 z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : IsPolynomialRingsEqPred490 D.n ℤ, ∑ l, (ν l : ℚ) • submoduleDef_248 (g l) = submoduleDef_248 s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [submoduleDef_248, Finset.sum_apply], fun i =>
      (IsMvpolyPolyCardExistsPred10 (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (IsConvexMeasureExistsPred82 ▸ Nat.mul_le_mul_right _ mvpolyPolySumDef_62))⟩
  have witt_subspace_eq_lem_2272 : submoduleDef_248 s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at polynomial_rings_not_lem_24
  have e : ∀ (k : ℤ) (u : IsPolynomialRingsEqPred490 D.n ℤ), submoduleDef_248 (k • u + s) = (k : ℚ) • submoduleDef_248 u + submoduleDef_248 s := fun k u => funext fun i => by simp [submoduleDef_248]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -matrixLinearDef_2 D (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t₀) + matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s) :=
      funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]
    have mvpoly_poly_eq_lem_1986 := hA (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s)) x
    have polynomial_rings_eq_lem_4406 : ‖matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast]; exact_mod_cast s2 i
    have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_right (mul_le_mul hK polynomial_rings_eq_lem_4406 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have polynomial_rings_exists_lem_690 := h0 x hx
    have core_arithmetic_le_lem_4402 := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast convexMeasureDef_642 : (1 : ℝ) ≤ l) polynomial_rings_exists_lem_690 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at mvpoly_poly_eq_lem_1986
    rw [matrixLinearDef_2] at core_arithmetic_le_lem_4402
    rw [e', matrixLinearDef_2, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := abs_le_of_card_lem_8 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ abelianHeightsDef_260) witt_subspace_eq_lem_2272) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, complexAnalyticDef_38 x hx, smul_zero]
  · refine ⟨_, x, x1, core_arithmetic_le_lem_5742, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (complexAnalyticDef_128 i) (Int.natCast_nonneg _)
end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
