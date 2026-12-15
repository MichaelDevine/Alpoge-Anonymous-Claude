import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.MatrixLinearNs144ProdEq2
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CombinatoricsGraph.KMatrixLinearEqPart2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs144
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Metric K
open H (matrix_linear_eq_lem_120)
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} {R a j r : ℕ} {F : ℕ → ℕ} {S : WittSubspaceNs1120}

theorem matrix_linear_eq_lem_2192 (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ _ _ _).symm
theorem poly_coeff_nat_deg_eq_lem (K : Type) [Field K] [CharZero K] {q : ℚ} (h : PolynomialRingsNs410 a q) : PolynomialRingsNs410 a (q : K) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  have := Polynomial.aeval_algHom_apply (Rat.castHom K).toIntAlgHom q P
  rw [k.2.2.2, map_zero] at this
  exact this⟩
theorem abs_exists_lem_268 {α : CoreArithmeticNs1920 D.n ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} (h : D.MatrixLinearNs62 D α) (m : z ∈ D.X) (c : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 z) = ⊥) :
    D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 (matrix_linear_eq_lem_120 D α z)) = ⊥ := by
  have matrixLinearDef_184 : ∀ a ∈ (D.submoduleDef_14 z).map α.mulVecLin, ∀ b ∈ (D.submoduleDef_14 z).map α.mulVecLin, ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, a1, rfl⟩ _ ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩
    have : ad D.L ℚ a *ᵥ b = 0 := c.le (Submodule.subset_span ⟨a, a1, b, mvpoly_poly_eq_lem_1986, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← h.2.2.1, ← mulVec_mulVec, this, mulVec_zero]
  have l : D.submoduleDef_14 (matrix_linear_eq_lem_120 D α z) ≤ (D.submoduleDef_14 z).map α.mulVecLin := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [matrixLinearDef_184 a ha b hb]
      exact zero_mem _
    · rw [L.submodule_mem_lem_98]
      exact ⟨z, (L.matrix_linear_eq_lem_13516 m).2.2, rfl⟩
  exact Submodule.span_eq_bot.2 fun _ ⟨a, ha, b, hb, e⟩ => e.trans (matrixLinearDef_184 a (l ha) b (l hb))
theorem artin_galois_prop_lem_1672 (c : ComplexAnalyticNs30 D) {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (h : ∀ i, D.ComplexAnalyticNs154 (θ · i)) : DifferentiableOn ℂ (fun v => θ (c.pt v)) c.Ω := by
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  refine differentiableOn_pi.2 fun i => ?_
  obtain ⟨φ, d, k⟩ := h i
  exact (d.comp (LinearMap.toContinuousLinearMap c.B.mulVecLin).differentiable.differentiableOn
    fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr fun v m => (k _ (c.bij.1 v m).1).trans (congrArg φ (e v m))

section
variable (B : ContainsSpecialLinear R)
include B
theorem abs_eq_lem_1174 : {α : CoreArithmeticNs1920 D.n ℚ | MatrixLinearNs1734 R α}.Finite :=
  Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (((CoreArithmeticNs186.polynomialRingsDef_528 R {z | PolynomialRingsNs410 R z} B fun _ => id).1.preimage
    (Rat.cast_injective (α := ℂ)).injOn).subset (s := _) (t := {q : ℚ | PolynomialRingsNs410 R q}) fun _ => poly_coeff_nat_deg_eq_lem ℂ)
theorem matrix_linear_eq_lem_1092 (n : D.n ≤ R) {α : CoreArithmeticNs1920 D.n ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearNs1734 R α) (k : IsArtinGaloisEqPred1018 ℝ R z) : IsArtinGaloisEqPred1018 ℝ (A 9 R) (matrix_linear_eq_lem_120 D α z) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) D.n 0 := ⟨n⟩
  have : K.LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 B) z 0 := ⟨k⟩
  have u : K.LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 B) (α.map (Rat.cast : ℚ → ℝ)) 0 := ⟨fun y => poly_coeff_nat_deg_eq_lem ℝ (h y.1 y.2.1)⟩
  unfold matrix_linear_eq_lem_120
  generalize α.map (Rat.cast : ℚ → ℝ) = M at u
  exact core_arithmetic_le_lem (coreArithmeticDef_2880 B) 9
theorem small (l : r ≤ R) (l' : j ≤ R) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 R G) {u : Fin r → ℂ}
    (e : ∀ p, G p → ∃ s : ℂ, p.2 = s • u) {i : Fin r} (n : u i ≠ 0) (x : ∃ v, G (v, (u i)⁻¹ • u)) :
    IsArtinGaloisEqPred1018 ℂ (A 20 R) (prod_eq_lem_2 j ((u i)⁻¹ • u)) := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 B
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) r 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) j 0 := ⟨l'⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 B) h).comp
  have d : IsArtinGaloisEqPred1512 (A 12 R) fun w : Fin r → ℂ => (∃ v, G (v, w)) ∧ w i = 1 := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 B) 12
  have k := ((ncard_abs_exists_lem_6 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (absDef (coreArithmeticDef_2880 B) _ 12) d ⟨x, inv_mul_cancel₀ n⟩).2 ((Set.countable_singleton ((u i)⁻¹ • u)).mono
    fun w ⟨⟨v, p⟩, q⟩ => by
      obtain ⟨s, (rfl : w = _)⟩ := e _ p
      exact congrArg (· • u) (eq_inv_of_mul_eq_one_left q))).1
  rw [matrix_linear_eq_lem_2192] at k
  generalize (u i)⁻¹ • u = w at k
  have : K.LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 B) w 17 := ⟨k⟩
  exact fun t => core_arithmetic_le_lem (coreArithmeticDef_2880 B) 20 (b := ∏ l, w (t.1 l)) (by decide) t.2
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {μ : Type} [Fintype μ] (l : Fintype.card μ ≤ R) {W : Set (μ → ℂ)} (h : ∀ w ∈ W, IsArtinGaloisEqPred1018 ℂ R w) {v c : μ → ℂ} {s m : ℝ}
    (core_arithmetic_eq_lem_15176 : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) (hc : ∀ w ∈ W, ‖c ⬝ᵥ w‖ ≤ s) (hm : ∀ i, ‖v i‖ ≤ m) :
    ∃ n ≤ R, ‖c ⬝ᵥ v‖ ≤ n * (s * (Fintype.card μ * ((A 17 R + 1 : ℕ) * m))) := by
  obtain ⟨n, hn, M, w, ⟨N, e⟩, sp⟩ := matrix_linear_eq_of_mvpoly_poly_lem W
  obtain ⟨t, rfl⟩ := sp v core_arithmetic_eq_lem_15176
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (Fintype.card μ) 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) n 0 := ⟨hn.trans l⟩
  have : K.LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 B) M 0 := ⟨fun y => h _ (w y.2.1) (y.1, y.2.2)⟩
  have d : IsArtinGaloisEqPred1512 (A 12 R) fun N : Matrix (Fin n) μ ℂ => N * M = 1 := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 B) 12
  obtain ⟨N', e', k⟩ := (ncard_abs_exists_lem_6 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (absDef (coreArithmeticDef_2880 B) _ 12) d e).1
  rw [matrix_linear_eq_lem_2192] at k
  exact ⟨n, hn.trans l, core_arithmetic_lt_lem_330 e' (fun a i => (CoreArithmeticNs186.norm_le_lem_130 _ _ (k (a, i, ()))).1.trans_eq (Nat.cast_succ _).symm) (fun a => hc _ (w a)) hm⟩
end

theorem val_mem_lem (g : PolynomialRingsNs712 F) (N : ExplicitInequalities F S) (cm : CombinatoricsGraphNs366 F) (core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6 F) (norm_exists_lem_134 : IsDiffExistsPred10 F) : IsMatrixLinearEqPred1446 (IsCombinatoricsGraphLePred60 F) S := by
  intro D R b sd l j matrix_linear_eq_lem_12936 P s hP hs x hx y hy
  have up : ∀ {i k : ℕ}, i ≤ k → F^[i] R ≤ F^[k] R := fun h => J.abs_le_of_mono_lem_12 g h R
  have lv : ∀ i, ConvexMeasureSitesNs 3 (F^[i] R) := fun i => ⟨by decide, dvd_rfl, le_trans (by decide) (core_arithmetic_le_lem_846 g sd i).1⟩
  have nm : MatrixLinearNs1586 (S.C D) 3 (F^[1] R) := N.nm D 3 R sd (lv 0)
  have matrixLinearDef_1292 := fun z => N.matrixLinearDef_1292 D D 0 z 3 3 _ (core_arithmetic_le_lem_846 g sd 9) (core_arithmetic_le_lem_846 g sd 9) (lv 9) (lv 9)
    fun _ _ => (K.LinearRecurrenceNs138.mvpoly_poly_eq_lem_20 (K := ℚ) (s := coreArithmeticDef_1832 g sd.1) (β := ℚ)).up (j := 9) (by decide) ()
  rw [← Function.iterate_succ_apply' F] at matrixLinearDef_1292
  obtain ⟨k, hk, -, -, polynomial_rings_iff_lem_218, -⟩ := nm.bs
  have hr := nm.r
  have sc := nm.sc
  generalize (S.C D).θ 3 = θ at *
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have one : ∀ {n : ℕ} {u v : IsPolynomialRingsEqPred490 D.n ℝ}, ‖u - v‖ ≤ 1 / n → ‖u‖ ≤ ‖v‖ + 1 := fun {n u v} h => by
    linarith [norm_sub_norm_le u v, (one_div (n : ℝ)).trans_le (Nat.cast_inv_le_one n)]
  have : ∀ i, CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) (F^[i] R) i := fun i => ⟨le_rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) j 0 := ⟨matrix_linear_eq_lem_12936⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) k 1 := ⟨hk⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) ((S.C D).r 3) 1 := ⟨hr⟩
  have core_arithmetic_ne_zero_lem_632 : ∀ u : IsPolynomialRingsEqPred490 D.n ℝ, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → mvpoly_poly_coeff_ne_zero_lem (F^[2] R) u ≤ (F^[5] R : ℕ) := fun u h =>
    artin_galois_le_lem_3524 (a := F^[1] R + 2) (by exact_mod_cast h) (absDef (coreArithmeticDef_1832 g sd.1) _ 5)
  have r2 : ∀ {n : ℕ}, F^[2] R ≤ n → ((F^[1] R : ℕ) : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (absDef (coreArithmeticDef_1832 g sd.1) (F^[1] R + 2) 2).trans h
  obtain ⟨z, surjDef_24, norm_abs_le_lem_50, zc⟩ := cm.at g sd 0 1
  obtain ⟨c, -, -, ch⟩ := (norm_exists_lem_134.at g sd 0 1).1
  obtain ⟨α₁, ⟨a1, a2⟩, IsMatrixLinearLePred76⟩ := Set.exists_max_image {α | ArtinGaloisNs2100 D (F^[2] R) α ∧ ‖matrix_linear_eq_lem_120 D α z - z‖ ≤ 1 / (F^[1] R : ℕ)}
    (fun α => ‖θ (matrix_linear_eq_lem_120 D α z)‖) ((abs_eq_lem_1174 (core_arithmetic_le_lem_846 g sd 2).1).subset fun _ h => h.1.2) (by_contra fun n => by
      have := core_arithmetic_eq_lem_9302.at g sd 1 2 (by decide) _ (Nat.zero_le _) _ (-1) (MatrixLinearNs826.K.polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 (MvPolynomial.isHomogeneous_zero _ _ 0)) z surjDef_24
        (fun α p q => (n ⟨α, p, q⟩).elim) z surjDef_24.1
      linarith [(norm_nonneg _).trans this, norm_le_lem_444 (b := F^[2] R) (y := z)])
  have h_eq_hyp_9278 : matrix_linear_eq_lem_120 D α₁ z ∈ D.X := a1.1.2.2.2 z surjDef_24.1
  have cont_eq_lem_72 := abs_exists_lem_268 a1.1 surjDef_24.1 zc
  have coreArithmeticDef_1110 : IsArtinGaloisEqPred1018 ℝ (F^[8] R) (matrix_linear_eq_lem_120 D α₁ z) :=
    matrix_le_lem_198 (matrix_linear_eq_lem_1092 (core_arithmetic_le_lem_846 g sd 2).1 (core_arithmetic_le_lem_846 g sd 2).2.1.1 a1.2 (matrix_le_lem_198 norm_abs_le_lem_50 (up (by decide)))) (artin_galois_le_lem_1066 g R)
  have wn : ‖matrix_linear_eq_lem_120 D α₁ z‖ ≤ (F^[1] R : ℕ) + 1 := by linarith [one a2, surjDef_24.2]
  have hb : ∀ u ∈ D.X, ‖θ u‖ ≤ ‖θ (matrix_linear_eq_lem_120 D α₁ z)‖ * mvpoly_poly_coeff_ne_zero_lem (F^[2] R) u := fun u m =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) norm_le_lem_444.le)).2 fun i => core_arithmetic_eq_lem_9302.at g sd 1 2 (by decide) k hk _ _ (polynomial_rings_iff_lem_218 i) z surjDef_24
      (fun α p q => (norm_le_pi_norm _ i).trans (IsMatrixLinearLePred76 α ⟨p, q⟩)) u m
  clear IsMatrixLinearLePred76 a2
  generalize matrix_linear_eq_lem_120 D α₁ z = w at *
  have hb' : ∀ u ∈ D.X, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → ‖θ u‖ ≤ ‖θ w‖ * (F^[5] R : ℕ) := fun u m h =>
    (hb u m).trans (mul_le_mul_of_nonneg_left (core_arithmetic_ne_zero_lem_632 u h) (norm_nonneg _))
  have s0 : 0 < ‖θ w‖ := (mul_pos_iff_of_pos_right norm_le_lem_444).1 (one_pos.trans_le (sc.ge.trans (hb _ sumDef_200)))
  obtain ⟨-, c1, c2⟩ := ch w h_eq_hyp_9278
  have norm_sum_eq_lem_28 : ∀ u ∈ D.X, ‖u - w‖ ≤ 1 / (F^[7] R : ℕ) → ∃ i, θ u i ≠ 0 ∧ ‖(θ u i)⁻¹‖ ≤ 4 / ‖θ w‖ := fun u m h => by
    have core_arithmetic_iff_lem_736 : mvpoly_poly_coeff_ne_zero_lem (F^[1] R) w ≤ (F^[5] R : ℕ) := (norm_le_lem_670 (up (by decide))).trans (core_arithmetic_ne_zero_lem_632 w (by linarith))
    have p0 := norm_le_lem_444.trans_le core_arithmetic_iff_lem_736
    have := sum_ne_zero_of_abs_lem (f := fun v => θ (c.pt v)) (c := c.cd w) (v := c.cd u) core_arithmetic_le_lem_1252 core_arithmetic_iff_lem_736
      ((artin_galois_prop_lem_1672 c fun i => (polynomial_rings_iff_lem_218 i).1.1).mono fun v a => (c1 v (ball_subset_closedBall a)).1) (fun v a => by
        obtain ⟨p, q⟩ := c1 v (ball_subset_closedBall a)
        have := (q.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 a).le norm_le_lem_444.le)).trans_eq (mul_inv_cancel₀ norm_le_lem_444.ne')
        rw [(c.bij.2 w h_eq_hyp_9278).2.1]
        exact hb' _ (c.bij.1 v p).1 (by linarith [norm_sub_norm_le (c.pt v) w]))
      ((c2 u m).trans (mul_le_mul_of_nonneg_left (h.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast absDef (coreArithmeticDef_1832 g sd.1) (4 * F^[5] R ^ 3) 7))) norm_le_lem_444.le))
    rw [(c.bij.2 w h_eq_hyp_9278).2.1, (c.bij.2 u m).2.1] at this
    exact matrix_linear_mem_of_mvpoly_poly_lem_134 s0 this
  obtain ⟨mvpoly_poly_eq_lem_1628, coreArithmeticDef_660⟩ := rep hP
  obtain ⟨n, hn, fin⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 (core_arithmetic_le_lem_846 g sd 13).1 (absDef (coreArithmeticDef_1832 g sd.1) _ 13) (v := prod_eq_lem_2 j (θ y)) (c := mvpoly_poly_eq_lem_1628) (s := (4 / ‖θ w‖) ^ j * s)
    (W := {v | ∃ α, ArtinGaloisNs2100 D (F^[8] R) α ∧ ‖matrix_linear_eq_lem_120 D α w - w‖ ≤ 1 / (F^[7] R : ℕ) ∧ ∃ i, θ (matrix_linear_eq_lem_120 D α w) i ≠ 0 ∧
      ‖(θ (matrix_linear_eq_lem_120 D α w) i)⁻¹‖ ≤ 4 / ‖θ w‖ ∧ v = prod_eq_lem_2 j ((θ (matrix_linear_eq_lem_120 D α w) i)⁻¹ • θ (matrix_linear_eq_lem_120 D α w))})
    (by
      rintro _ ⟨α, p, -, i, n, -, rfl⟩
      have q : submoduleMatrixMatrixDef_2 (0 : CoreArithmeticNs1920 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
      have d := matrixLinearDef_1292 _ (matrix_le_lem_198 (matrix_linear_eq_lem_1092 (core_arithmetic_le_lem_846 g sd 8).1 (core_arithmetic_le_lem_846 g sd 8).2.1.1 p.2 coreArithmeticDef_1110) (artin_galois_le_lem_1066 g R))
        ⟨fun _ => by rw [zero_mul, mul_zero], ⟨by rw [q, mul_zero], abs_exists_lem_268 p.1 h_eq_hyp_9278 cont_eq_lem_72⟩, fun _ _ => by
          rw [q, zero_mulVec, zero_add]; exact p.1.2.2.2 w h_eq_hyp_9278⟩
      simp only [q, zero_mulVec, zero_add] at d
      exact matrix_le_lem_198 (small (core_arithmetic_le_lem_846 g sd 10).1 (hr.trans (up (by decide))) (matrix_linear_eq_lem_12936.trans (up (i := 0) (by decide))) d
        (fun _ ⟨_, _, _, t, _, _, e⟩ => ⟨t, congrArg Prod.snd e⟩) n ⟨_, w, h_eq_hyp_9278, 1, _, one_ne_zero, inv_ne_zero n, rfl⟩) (artin_galois_le_lem_1066 g R))
    (fun c' h => by
      obtain ⟨Q, hQ, coreArithmeticDef_482⟩ := convex_measure_exists_lem_240 c'
      have := core_arithmetic_eq_lem_9302.at g sd 7 8 (by decide) _ (absDef (coreArithmeticDef_1832 g sd.1) _ 7) _ 0 (MatrixLinearNs826.K.polynomial_rings_eq_of_mvpoly_poly_lem_42 polynomial_rings_iff_lem_218 hQ) w
        ⟨h_eq_hyp_9278, by linarith [r2 (up (k := 7) (by decide))]⟩ (fun α p q => by
          obtain ⟨i, n, e⟩ := norm_sum_eq_lem_28 _ (p.1.2.2.2 w h_eq_hyp_9278) q
          have := h _ ⟨α, p, q, i, n, e, rfl⟩
          rw [matrix_eq_lem_534, dotProduct_smul, ← coreArithmeticDef_482] at this
          exact norm_le_zero_iff.2 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero n)))) y hy
      rwa [zero_mul, norm_le_zero_iff, coreArithmeticDef_482] at this)
    (by
      rintro _ ⟨α, p, q, i, -, e, rfl⟩
      rw [matrix_eq_lem_534, dotProduct_smul, ← coreArithmeticDef_660, norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e j) (hs _ ⟨p.1.2.2.2 w h_eq_hyp_9278, by linarith [one q, r2 (artin_galois_le_lem_1132 g l)]⟩)
        (norm_nonneg _) (by positivity))
    (card_supp_le_of_tot_deg_lem_4 _)
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) n 13 := ⟨hn⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) (A 17 (F^[13] R)) 15 := ⟨artin_galois_le_lem_1066 g R⟩
  rw [coreArithmeticDef_660]
  refine matrix_linear_prop_of_mvpoly_poly_lem_14 s0 ((norm_nonneg _).trans (hs z (artin_galois_prop_lem_1860 (artin_galois_le_lem_1132 g l) surjDef_24))) (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) fin
    (hb' x hx.1 (by linarith [(artin_galois_prop_lem_1860 (up (i := 0) (k := 1) (by decide)) hx).2])) ?_
  exact_mod_cast (absDef (coreArithmeticDef_1832 g sd.1) (n * (Fintype.card (Fin j → Fin ((S.C D).r 3)) * ((A 17 (F^[13] R) + 1) * (4 * F^[5] R) ^ j))) 30).trans
    (artin_galois_le_lem_1132 g l)

end PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs144
