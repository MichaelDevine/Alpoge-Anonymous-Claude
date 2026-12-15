import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3
import Proofs.MatrixLinear.ArtinGaloisNs74NatDegEq

noncomputable section

open MvPolynomial Arithmetic2.Hyperbolic.ArtinGaloisNs74

namespace Arithmetic2.Hyperbolic.Log2.ArtinGaloisNs74

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n}

theorem matrix_linear_prop_of_mvpoly_poly_lem_204 {M : ℕ} {x : Fin (M + 1) → K} {C : Pair (M + 1) n}
    {u : ComplexAnalyticNs16 C Z} (h_step_hyp_40508 : IsMvpolyPolyLinIndepLePred) (hL : IsMvpolyPolyPropPred78 x ξ t Δ u) {m : ℕ}
    (c : Fin m → ℂ) (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
      ‖∑ a, c a * mvpolyPolyDef_1128 p (F a)‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) ^ E ≤ B * (1 + matrixNormSumDef p.1) ^ j)
    (a : Fin m) : AbelianHeightsNs520 k x ξ E j (mvpolyPolyDef_778 ξ t (F a)) := by
  obtain ⟨IsConvexMeasureExistsPred82, hX⟩ := hL
  choose X h_step_hyp_56260 h_step_hyp_60080 using hX
  intro b
  have h_step_hyp_7180 := h_step_hyp_40508 k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * mvpolyPolyDef_532 l ^ j)) (B * ((n : ℝ) + 1) ^ j) IsConvexMeasureExistsPred82 hc ?_ a
  · refine matrix_linear_prop_lem_1806 (pow_ne_zero E (poly_ne_zero_lem_20 IsConvexMeasureExistsPred82)) ?_
    have hg : (fun l => mvpolyPolyDef_778 ξ t (Polynomial.C (Δ ^ E * mvpolyPolyDef_532 l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [poly_eq_of_mvpoly_lem_40, map_mul, map_pow, map_pow, matrix_linear_prop_lem_300]
    have hf : mvpolyPolyDef_778 ξ t (F a * X b ^ E) = mvpolyPolyDef_778 ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1280, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_1280, polynomial_rings_eq_of_mvpoly_poly_lem_1280, h_step_hyp_60080 b]
      ring
    rw [hg, hf] at h_step_hyp_7180
    exact h_step_hyp_7180
  · intro p hp
    set D := eval p.1 Z.matrix_linear_eq_lem_10600
    have hD : D ≠ 0 := hp.2
    have h_le_hyp_15196 : mvpolyPolyDef_1128 p (X b) = Z.artin_galois_eq_lem_56 u.num 1 p b * D := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_610, ← h_step_hyp_56260 b]
      simp only [CombinatoricsGraphNs30.artin_galois_eq_lem_56, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (F a * X b ^ E)) p =
        (∑ a, c a * mvpolyPolyDef_1128 p (F a)) * (Z.artin_galois_eq_lem_56 u.num 1 p b * D) ^ E := by
      simp only [← polynomial_rings_eq_of_mvpoly_poly_lem_610, map_mul, map_pow, h_le_hyp_15196, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (Polynomial.C (Δ ^ E * mvpolyPolyDef_532 l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_610, poly_eq_of_mvpoly_lem_48, map_mul, map_pow, map_pow, ← IsConvexMeasureExistsPred82.1, map_mul, map_pow,
        map_pow, matrix_linear_prop_lem_1292]
    rw [hsum, hG]
    set σ := ∑ a, c a * mvpolyPolyDef_1128 p (F a)
    set Y := Z.artin_galois_eq_lem_56 u.num 1 p
    have hn : matrixNormSumDef (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [matrixNormSumDef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have h_le_hyp_1480 : ‖Y b‖ ^ 2 ≤ matrixNormSumDef Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have hpos : 0 < (1 + matrixNormSumDef p.1) ^ j := by
      have : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + matrixNormSumDef p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * matrixNormSumDef Y ^ E := by
        have : 0 ≤ matrixNormSumDef Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith [hb p hp]
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * matrixNormSumDef Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_le_hyp_1480 E) (by positivity)
        _ ≤ B * (1 + matrixNormSumDef p.1) ^ j := hb p hp
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sum_le_lem_142 p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end Arithmetic2.Hyperbolic.Log2.ArtinGaloisNs74

namespace Arithmetic2.Hyperbolic.Log2

open ArtinGaloisNs74 in
theorem MatrixLinearNs1574 : AbelianHeightsNs386 := by
  intro h_step_hyp_40508 k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, h_mem_hyp_232, hFc⟩ := mvpoly_poly_lin_indep_exists_lem k S
  have IsConvexMeasureExistsPred82 := hL.1
  set d := Z.eqn.natDegree
  have IsPolyCoeffNatDegLePred6 : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, mvpolyPolyDef_778 ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact IsPolyCoeffNatDegLePred6 i a
    by_contra coeff_ne_zero_of_val_lem
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt coeff_ne_zero_of_val_lem).2 (Polynomial.mem_degreeLT.1 hQ')
    exact coeff_ne_zero_of_val_lem (matrix_linear_eq_zero_of_mvpoly_poly_lem_94 IsConvexMeasureExistsPred82 hlt h0)
  have h_mem_hyp_2074 : ∀ i, S i ∈ Submodule.span ℂ (mvpolyPolyMvpolyDef_172 '' A) := by
    intro i
    rw [h_mem_hyp_232 i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [mvpoly_poly_eq_lem_278]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨w, hw, h_step_hyp_3576⟩ := IsCoreArithmeticExistsPred22 ξ t A (Set.finite_range _) hinj S hS h_mem_hyp_2074
  refine ⟨w, hw, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hwa⟩ := h_step_hyp_3576 a
  rw [hwa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine matrix_linear_prop_of_mvpoly_poly_lem_204 h_step_hyp_40508 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [h_mem_hyp_232 i, mvpoly_poly_sum_eq_lem_34] at this

end Arithmetic2.Hyperbolic.Log2
