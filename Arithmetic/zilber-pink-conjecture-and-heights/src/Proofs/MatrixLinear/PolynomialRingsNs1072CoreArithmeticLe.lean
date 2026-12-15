import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2
import Proofs.MatrixLinear.MatrixLinearNs2232ContNormExists
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
variable {D : PolynomialRingsNs280}

theorem core_arithmetic_le_lem_6338 : F.MatrixLinearNs992 := complex_analytic_eq_lem_476 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478
theorem abs_le_of_card_lem_8 {V : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {t t' : IsPolynomialRingsEqPred490 D.n ℤ} (pr : ∀ x ∈ D.X, ‖x‖ ≤ -matrixLinearDef_2 D (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t')) x) (h : D.ArtinGaloisNs1668 V y)
    (m : submoduleDef_248 t ∈ V) (o : ∀ x ∈ V, (submoduleDef_248 t' - submoduleDef_248 t) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) : ∃ x ∈ D.submoduleAbsDef V y, MatrixLinearNs946 D V t x := by
  obtain ⟨⟨N, d⟩, e, -⟩ := core_arithmetic_le_lem_6338 D V y h
  obtain ⟨v, pj⟩ := (e N).1 d
  obtain ⟨x, hx, -, p⟩ := MatrixLinearNs2232.lin_indep_iff_of_mvpoly_poly_lem D t' V y N v pr h pj
  have k : (N : ℚ) • submoduleDef_248 t = submoduleDef_248 (v *ᵥ t') := sub_eq_zero.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h (sub_mem (V.smul_mem _ m) (pj.2 t').1) fun a ha => by
    have a1 := (pj.2 t').2 a ha
    have a2 := o a ha
    rw [sub_dotProduct, sub_eq_zero] at a2
    rwa [sub_dotProduct, smul_dotProduct, a2, ← smul_dotProduct, ← sub_dotProduct] at a1)
  exact ⟨x, hx, m, fun a ha z => p a ha (by rw [← k, mulVec_smul, z, smul_zero])⟩

open Polynomial in
theorem matrix_linear_iff_of_submodule_lem_24 (t₀ : IsPolynomialRingsEqPred490 D.n ℤ) : ∃ c : ℕ, ∀ V y (B : ℕ), D.ArtinGaloisNs1668 V y → MatrixLinearNs1724 V B → ∃ (l : ℤ) (w : IsPolynomialRingsEqPred490 D.n ℤ), 0 < l ∧ submoduleDef_248 w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • submoduleDef_248 t₀ - submoduleDef_248 w) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  obtain ⟨a, ha⟩ := card_eq_lem_12 (D.n + 1)
  obtain ⟨b, hb⟩ := core_arithmetic_prop_lem_2 D.n
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => max (matrix_linear_mem_lem_2370 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs
  have K1 : ∀ i j, |matrix_linear_mem_lem_2370 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H⟩ := polynomialRingsDef_2 (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun V y B h sp => ?_⟩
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
    have matrix_le_lem_204 : matrix_linear_mem_lem_2370 D.L ℚ *ᵥ submoduleDef_248 s = submoduleDef_248 (matrix_linear_mem_lem_2370 D.L ℤ *ᵥ s) := (matrix_linear_eq_of_matrix_lem_974 _ _).symm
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
