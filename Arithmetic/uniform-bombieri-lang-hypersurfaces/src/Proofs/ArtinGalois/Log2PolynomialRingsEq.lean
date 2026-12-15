import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3
import Proofs.ArtinGalois.HyperbolicArtinGaloisEqPart3

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic.ArtinGaloisNs486

namespace Arithmetic2.Hyperbolic.Log2

namespace ArtinGaloisNs3130

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1090 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : Space2 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_prop_lem_2890 [Algebra k ℂ] (Y₀ Y : ArtinGaloisNs80 k K) (S : Set (Space2 (Y.M + 1)))
    (hS : IsMvpolyPolyIffPred36 (k := k) Y.x S) :
    ∃ (dA h_le_hyp_2858 : ℕ) (a₀ : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k)
      (q : K),
      q ≠ 0 ∧ (∀ i, (a₀ i).IsHomogeneous (1 + dA)) ∧ (∀ l, (b l).IsHomogeneous (1 + h_le_hyp_2858)) ∧
        (∀ i, aeval Y.x (a₀ i) = q * Y₀.x i) ∧ aeval Y.x h ≠ 0 ∧
          ∀ y ∈ S, ∀ l, aeval (fun i => aeval y (a₀ i)) (b l) = aeval y h * y l := by
  obtain ⟨dA, A, CoreArithmeticNs1878, hA, _, h_le_hyp_9270, h_eq_hyp_7572⟩ := card_exists_of_log_height_lem (k := k) Y.x 0 Y.x_zero Y₀.x
    (fun i => by rw [Y.adjoin_x]; exact IntermediateField.mem_top)
  obtain ⟨h_le_hyp_2858, b, h_tendsto_hyp_68, hbt, polynomial_rings_eq_lem_496⟩ :=
    mvpoly_poly_exists_lem_198 (AlgHom.id k K) Y₀.x 0 Y₀.x_zero Y.x Y.x_zero
    (fun l => by simp only [AlgHom.id_apply]; rw [Y₀.adjoin_x]; exact IntermediateField.mem_top)
  have hAx : (fun i => aeval Y.x (A i)) = fun i => aeval Y.x CoreArithmeticNs1878 * Y₀.x i :=
    funext fun i => by rw [h_eq_hyp_7572, mul_comm]
  have h_step_hyp_27764 : ∀ (p : MvPolynomial (Fin (Y₀.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval Y.x (aeval A p) = aeval Y.x CoreArithmeticNs1878 ^ m * aeval Y₀.x p := fun p m hp => by
    rw [schemes_curves_eq_of_mvpoly_poly_lem, hAx, artin_galois_eq_of_mvpoly_poly_lem_112 hp]
  refine ⟨dA, h_le_hyp_2858, fun i => X 0 * A i, b, X 0 ^ h_le_hyp_2858 * aeval A (b 0), aeval Y.x CoreArithmeticNs1878, h_le_hyp_9270,
    fun i => (isHomogeneous_X _ _).mul (hA i), h_tendsto_hyp_68, fun i => ?_, ?_, fun y hy l => ?_⟩
  · rw [map_mul, aeval_X, Y.x_zero, one_mul, h_eq_hyp_7572, mul_comm]
  · rw [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, one_mul, h_step_hyp_27764 _ _ (h_tendsto_hyp_68 0)]
    exact mul_ne_zero (pow_ne_zero _ h_le_hyp_9270) polynomial_rings_eq_lem_496
  · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
        MvPolynomial (Fin (Y.M + 1)) k).IsHomogeneous (1 + dA * (1 + h_le_hyp_2858)) :=
      ((isHomogeneous_X _ _).mul ((h_tendsto_hyp_68 l).aeval A hA)).sub
        ((isHomogeneous_X _ _).mul ((h_tendsto_hyp_68 0).aeval A hA))
    have h0 := ((hS y).1 hy).2 _ _ hH (by
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, h_step_hyp_27764 _ _ (h_tendsto_hyp_68 l), h_step_hyp_27764 _ _ (h_tendsto_hyp_68 0),
        hbt l, Y.x_zero]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    have core_arithmetic_eq_lem_15176 : (fun i => aeval y (X 0 * A i)) = fun i => y 0 * aeval y (A i) :=
      funext fun i => by rw [map_mul, aeval_X]
    rw [core_arithmetic_eq_lem_15176, artin_galois_eq_of_mvpoly_poly_lem_112 (h_tendsto_hyp_68 l), ← schemes_curves_eq_of_mvpoly_poly_lem y A, map_mul, map_pow, aeval_X]
    linear_combination y 0 ^ h_le_hyp_2858 * h0

end ArtinGaloisNs3130

open ArtinGaloisNs3130 in
theorem artin_galois_eq_lem_142 : IsCoreArithmeticEqPred270 := by
  intro h_step_hyp_26900 hLog h_step_hyp_16184 h_step_hyp_57122 h_step_hyp_7826 k K _ _ _ _ Y n s d e g G hn matrix_linear_mem_lem_1702 hg hgx hG h_ne_zero_hyp_1812 hMod
  have : CharZero k := (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance
  obtain ⟨Y', hY'⟩ := hLog k K Y n s d g matrix_linear_mem_lem_1702 hg hgx
  obtain ⟨C, ω, ε, h_step_hyp_51832, hMin, hinner⟩ := h_step_hyp_16184 k K Y Y' n s d g matrix_linear_mem_lem_1702 hg hY'
  obtain ⟨ξ, D, idealNormIdealDiscrDef_2, ζ, h_step_hyp_12358, h_step_hyp_7254⟩ := h_step_hyp_57122 k K Y Y' n s d _ _ g ω ε matrix_linear_mem_lem_1702 hMin
  have hcone : IsMvpolyPolyIffPred36 (k := k) Y'.x C.matrix_linear_nonempty_lem_12 := h_step_hyp_51832.1
  obtain ⟨dA, h_le_hyp_2858, a₀, b, h, q, hq, ha₀, hb, hax, hhx, coreArithmeticDef_2274⟩ :=
    artin_galois_prop_lem_2890 Y Y' C.matrix_linear_nonempty_lem_12 hcone
  have h_mem_hyp_1406 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ (H : MvPolynomial (Fin (Y'.M + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval Y'.x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hcone y).1 hy).2 H m hH h0
  have h_eq_hyp_808 : (fun i => aeval Y'.x (a₀ i)) = fun i => q * Y.x i := funext hax
  have hbound : ∀ y ∈ C.tot_deg_ne_zero_lem_2, aeval y (h * aeval a₀ G) ≠ 0 →
      ∃ B, ∀ᶠ x in nhds y, C.IsDerivLePred x B := by
    intro y hy hy0
    rw [map_mul] at hy0
    have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
    have h_tendsto_hyp_40 : aeval (fun i => aeval y (a₀ i)) G ≠ 0 := by
      have := right_ne_zero_of_mul hy0
      rwa [schemes_curves_eq_of_mvpoly_poly_lem] at this
    refine h_step_hyp_26900 (Y'.M + 1) n (Y.M + 1) (1 + h_le_hyp_2858) (1 + dA) C
      {y : Space2 (Y.M + 1) | WittSubspaceNs904.IsArtinGaloisPropPred76 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0}
      (fun i => map (algebraMap k ℂ) (a₀ i)) (fun l => map (algebraMap k ℂ) (b l))
      (map (algebraMap k ℂ) h) (fun h0 => h0.1.1 rfl) ?_ hMod (by omega) (fun i => (hb i).map _)
      (fun i => (ha₀ i).map _) ?_ ?_ y hy ?_ ?_
    · rintro z ⟨⟨h_step_hyp_21172, h_step_hyp_24340⟩, l, hl⟩ c hc
      have hcz : c • z = fun i => c * z i := rfl
      refine ⟨⟨smul_ne_zero hc h_step_hyp_21172, fun G' e' hG' h0 => ?_⟩, l, ?_⟩
      · rw [hcz, artin_galois_eq_of_mvpoly_poly_lem_112 hG', h_step_hyp_24340 G' e' hG' h0, mul_zero]
      · rw [hcz, artin_galois_eq_of_mvpoly_poly_lem_112 (hg l)]
        exact mul_ne_zero (pow_ne_zero _ hc) hl
    · intro z hz
      obtain ⟨a, e₁, c, ha, hane, l, hl⟩ := hinner z hz
      have h_eq_hyp_1672 : (fun i => aeval Y'.x (a i)) = fun i => c * Y.x i := funext fun i => (ha i).2
      refine ⟨fun i => map (algebraMap k ℂ) (a i), ?_, fun z' hz' i i' => ?_⟩
      · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1090]
        refine ⟨⟨hane, fun G' e' hG' h0 => ?_⟩, l, hl⟩
        rw [← schemes_curves_eq_of_mvpoly_poly_lem]
        refine h_mem_hyp_1406 z hz.1 _ _ (hG'.aeval a fun i => (ha i).1) ?_
        rw [schemes_curves_eq_of_mvpoly_poly_lem, h_eq_hyp_1672, artin_galois_eq_of_mvpoly_poly_lem_112 hG', h0, mul_zero]
      · simp only [eval_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1090]
        have h0 := h_mem_hyp_1406 z' hz' (a i * a₀ i' - a i' * a₀ i) _
          (((ha i).1.mul (ha₀ i')).sub ((ha i').1.mul (ha₀ i))) (by
            rw [map_sub, map_mul, map_mul, (ha i).2, (ha i').2, hax, hax]
            ring)
        rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
        exact h0
    · intro z hz l
      simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1090]
      exact coreArithmeticDef_2274 z hz l
    · rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1090]
    · intro hmem
      apply h_tendsto_hyp_40
      simpa only [polynomial_rings_eq_of_mvpoly_poly_lem_1090, Set.mem_ofPred_eq] using hmem
  have coeff_ne_zero_of_val_lem : aeval Y'.x (h * aeval a₀ G) ≠ 0 := by
    rw [map_mul, schemes_curves_eq_of_mvpoly_poly_lem, h_eq_hyp_808, artin_galois_eq_of_mvpoly_poly_lem_112 hG]
    exact mul_ne_zero hhx (mul_ne_zero (pow_ne_zero _ hq) h_ne_zero_hyp_1812)
  obtain ⟨m, j, w, hjm, hw, hW⟩ := h_step_hyp_7826 k K n Y' C ω ε ξ D idealNormIdealDiscrDef_2 ζ (h * aeval a₀ G) hn h_step_hyp_51832 h_step_hyp_12358 coeff_ne_zero_of_val_lem
    (fun y hy hy0 => hbound y hy hy0)
  exact h_step_hyp_7254 m j w hjm hw hW

end Arithmetic2.Hyperbolic.Log2
