import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.MMatrixExists230

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.CombinatoricsGraphNs274
open PureShimura Matrix PureShimuraBounds.PolynomialRingsNs274 PureShimura.L PureShimura.Top.U
open PureShimura.LT.M (ArtinGaloisNs206 CoreArithmeticNs42 coreArithmeticDef_778 WittSubspaceNs304 artin_galois_prop_of_matrix_sum_lem matrix_exists_lem_230 matrix_linear_iff_lem_442 matrix_linear_eq_lem_7418 sum_eq_lem_570 mvpoly_poly_eq_lem_1212 matrix_eq_zero_lem_158 sum_eq_of_matrix_lem_262 matrix_sum_eq_zero_lem_18)
open PureShimura.Lie (CombinatoricsGraphNs366)
open PureShimura.Top (CoreArithmeticNs2402)
open PureShimuraBounds.K.CoreArithmeticNs186 (artin_galois_ne_zero_of_mvpoly_poly_lem_36)
variable {F G : Sc} {R n : ℕ} {σ τ ι K : Type} [Fintype ι] [DecidableEq ι] {E : CoreArithmeticNs2402} {L : MatrixMatrixSumStruct n}

theorem matrix_eq_lem_166 (s : LinearRecurrenceNs94) {x : ℂ} (h : PolynomialRingsNs410 R x) : PolynomialRingsNs410 R (s x) := coeff_ne_zero_lem_18 s.toRingHom h
theorem combinatorics_graph_prop_of_matrix_lem_20 [CommRing K] {a : Matrix σ σ K} {b : Matrix σ τ K} {c : Matrix τ σ K} {d : Matrix τ τ K} (p : CoreArithmeticNs3798 R a) (q : CoreArithmeticNs3798 R b)
    (r : CoreArithmeticNs3798 R c) (s : CoreArithmeticNs3798 R d) : CoreArithmeticNs3798 R (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [p i j, q i j, r i j, s i j]
omit [Fintype ι] in
theorem combinatorics_graph_eq_lem_3338 [CommRing K] (b : ContainsSpecialLinear R) {d : ι → K} (h : LinearRecurrenceNs128 R d) : CoreArithmeticNs3798 R (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)]
section
variable (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R)
include g b
theorem combinatorics_graph_eq_lem_3004 {z : ℂ} (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 (F R) z.re := polynomial_rings_le_lem_1476 ((artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.2 R z b).1 h (0 : Fin 2)) (artin_galois_le_lem_1810 g R)
theorem matrix_card_le_lem_40 {z : ℂ} (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 (F R) z.im := polynomial_rings_le_lem_1476 ((artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.2 R z b).1 h (1 : Fin 2)) (artin_galois_le_lem_1810 g R)
theorem matrix_eq_of_card_lem [Field K] (c : Fintype.card ι ≤ R) {M : Matrix ι ι K} (h : CoreArithmeticNs3798 R M) : CoreArithmeticNs3798 (F (F R)) M⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  exact artin_galois_eq_lem_796 (F := F) g (abs_lt_lem_418 (F := F) g b) (poly_coeff_nat_deg_ne_zero_lem (det_eq_lem_136 (F := F) g b c h)) (det_eq_lem_136 (F := F) g b c fun p q => by
    rw [updateRow_apply]; split_ifs; exacts [matrix_eq_lem_1094 b _ _, h p q])
theorem matrix_eq_lem_1598 {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ} (h : CoreArithmeticNs3798 R (J ι ℝ * X.map (Rat.cast : ℚ → ℝ))) : MatrixLinearNs1734 (F R) X := by
  have e : ∀ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i j, (J ι ℝ * Y) (.inr i) j = Y (.inl i) j ∧ -(J ι ℝ * Y) (.inl i) j = Y (.inr i) j :=
    fun Y i j => by simp [J, mul_apply, one_apply]
  rintro (i | i) j <;> refine polynomial_rings_eq_of_coeff_lem_18 (Rat.castHom ℝ) Rat.cast_injective ?_
  · have := polynomial_rings_le_lem_1476 (h (.inr i) j) (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g R)
    rwa [(e _ i j).1] at this
  · have := sum_le_lem_114 (F := F) g b (h (.inl i) j)
    rwa [(e _ i j).2] at this
theorem combinatorics_graph_prop_of_matrix_card_lem (K : ArtinGaloisNs206 E) (k : K.d ≤ R) (c : Fintype.card ι ≤ R) {m : ℕ} {β : Matrix ι (Fin m ⊕ Fin m) ℂ} {d N X} (p : CoreArithmeticNs3798 R β)
    (q : LinearRecurrenceNs128 R d) (r : CoreArithmeticNs3798 R N) (e : WittSubspaceNs304 K β d N X) : MatrixLinearNs1734 (F^[6] R) X := by
  refine matrix_eq_lem_1598 (F := F) g (artin_galois_le_lem_900 g b 5) ?_
  rw [e]
  exact fun i j => combinatorics_graph_eq_lem_3004 (F := F) g (artin_galois_le_lem_900 g b 4) (matrix_card_sum_le_lem (F := F) g (artin_galois_le_lem_900 g b 3) (((Finset.card_fin _).trans_le k).trans (up g R 0 3)) (fun t _ =>
    coeff_exists_lem_14 (F := F) g (artin_galois_le_lem_900 g b 2) (c.trans (up g R 0 2)) (coeff_exists_lem_14 (F := F) g (artin_galois_le_lem_900 g b 1) (c.trans (up g R 0 1))
      (fun i j => polynomial_rings_le_lem_1476 (coeff_ne_zero_lem_18 (starRingEnd ℂ) (matrix_eq_lem_166 (K.s t) (p j i))) (up g R 0 1))
      (coeff_exists_lem_14 (F := F) g b c (combinatorics_graph_eq_lem_3338 b fun i => matrix_eq_lem_166 (K.s t) (q i)) fun i j => matrix_eq_lem_166 (K.s t) (r i j)))
      fun i j => polynomial_rings_le_lem_1476 (matrix_eq_lem_166 (K.s t) (p i j)) (up g R 0 2)) i j)
theorem IsSubmoduleExistsPred84 [Nonempty ι] {J : IsPolynomialRingsEqPred490 n ℝ} (Q : CoreArithmeticNs42 L J E ι) (cm : CombinatoricsGraphNs366 E) {E' : CoreArithmeticNs2402} (hF : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) (K : ArtinGaloisNs206 E')
    (linear_recurrence_eq_lem_486 : K.d ≤ R) (linear_recurrence_eq_lem_500 : LinearRecurrenceNs128 R K.a) (linear_recurrence_eq_lem_320 : LinearRecurrenceNs128 R K.b) {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0) (core_arithmetic_le_lem_3474 : PolynomialRingsNs410 R δ)
    (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ E', (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E', PolynomialRingsNs410 R x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (hn : n ≤ R) (matrix_eq_zero_lem_168 : LinearRecurrenceNs128 R J) (s : MatrixLinearNs1250 R Q) : ∃ g ≤ F^[9] R, ∃ m ≤ F^[9] R, ∃ c : MatrixLinearNs642.CombinatoricsGraphNs30 L J g m,
      (∀ i, MatrixLinearNs1734 (F^[9] R) (c.ρ i)) ∧ (∀ i, MatrixLinearNs1734 (F^[9] R) (c.z i)) ∧ LinearRecurrenceNs128 (F^[9] R) c.t := by
  obtain ⟨m, ρ, z, t, ⟨hm, γ, h_mem_hyp_2934, β, h_le_hyp_11092, h_le_hyp_1686, h_card_le_hyp_254, u, w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩, a, b', c, d, e⟩ := artin_galois_prop_of_matrix_sum_lem K hF cm.2.2
    (B := fun k => Q.ρ (Pi.single k 1)) (y := J) d1 d2 d3 sg Q.artinGaloisDef_934
    (fun p => (hF _).2 (Q.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using Q.mvpolyPolySumDef_28 (Pi.single k 1)) fun σ => by
      simpa only [mvpoly_poly_eq_lem_1212 Q.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, mvpoly_poly_eq_lem_10] using Q.matrix_linear_eq_lem_5466 σ
  obtain ⟨τ, p, q⟩ := matrix_linear_eq_lem_7418 (e _ rfl).1 (e _ rfl).2
  have sd : LinearRecurrenceNs128 (F^[2] R) fun p => δ * γ * Q.h p := fun p => artin_galois_eq_lem_796 (F := F) g (abs_lt_lem_418 (F := F) g b) (artin_galois_eq_lem_796 (F := F) g b core_arithmetic_le_lem_3474 h_mem_hyp_2934) (polynomial_rings_le_lem_1476 (s.2.1 p) (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g R))
  have sβ : CoreArithmeticNs3798 (F^[3] R) β := fun p j => by
    rcases h_le_hyp_11092 p j with x | ⟨k, x⟩ | ⟨k, q, x⟩ <;> rw [x]
    · exact polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g b 3))
    · exact polynomial_rings_le_lem_1476 (linear_recurrence_eq_lem_500 k) (up g R 0 3)
    · rw [div_eq_mul_inv]
      exact artin_galois_eq_lem_796 (F := F) g (artin_galois_le_lem_900 g b 2) (polynomial_rings_le_lem_1476 (sum_le_lem_114 (F := F) g b (linear_recurrence_eq_lem_320 k)) (up g R 1 2)) (poly_coeff_nat_deg_ne_zero_lem (sd q))
  have sz := fun N X (r : CoreArithmeticNs3798 (F^[1] R) N) => combinatorics_graph_prop_of_matrix_card_lem g (artin_galois_le_lem_900 g b 3) K (linear_recurrence_eq_lem_486.trans (up g R 0 3)) (s.1.trans (up g R 0 3)) (N := N) (X := X) sβ
    (sd.mono (up g R 2 3)) (r.mono (up g R 1 3))
  refine ⟨m, ?_, _, linear_recurrence_eq_lem_486.trans (up g R 0 9), ⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u =>
    congrFun (Q.core_arithmetic_exists_lem_904 ((sum_eq_lem_570 _ _).trans ((a c).1 u))), fun i j => (a _).2 i j (by
      rw [← Q.lie, sum_eq_lem_570]; simp only [matrix_eq_zero_lem_158, Rat.cast_intCast]), b', c, d, p, q⟩, fun i => sz _ _ ((s.2.2 i).mono (witt_subspace_le_of_fin_place_ideal_lem_2 (F := F) g R)) (h_le_hyp_1686 i),
    fun i => sz _ _ (combinatorics_graph_eq_lem_3338 (abs_lt_lem_418 (F := F) g b) fun _ => artin_galois_eq_lem_796 (F := F) g b core_arithmetic_le_lem_3474 (linear_recurrence_eq_lem_500 i)) (h_card_le_hyp_254 i), fun k => ?_⟩
  · rw [hm, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.mul_le_mul s.1 linear_recurrence_eq_lem_486).trans (show _ ≤ tensorPower R by nlinarith [sqrt_norm_sum_le_lem R])).trans ((artin_galois_le_lem_2222 g b (k := 1)).trans (up g R 1 9))
  have mvpoly_poly_ideal_mem_lem_34 : LinearRecurrenceNs128 (F^[4] R) u := fun v => by
    obtain ⟨ε, x, y⟩ := complexAnalyticDef_38 v (Classical.arbitrary ι)
    have y' := congrArg Complex.im y
    have l : PolynomialRingsNs410 (F^[2] R) (((2 : ℂ) • ∑ k, (J k : ℂ) • (Q.ρ (Pi.single k 1)).map (K.s v)) (Classical.arbitrary ι) (Classical.arbitrary ι)) := by
      rw [Matrix.smul_apply, Matrix.sum_apply, two_smul]
      have := sum_mem_lem_512 (F := F) g b (s := Finset.univ) ((Finset.card_fin n).trans_le hn) (fun k => coeff_ne_zero_lem_18 Complex.ofRealHom (matrix_eq_zero_lem_168 k))
        fun k => matrix_eq_lem_166 (K.s v) (s.2.2 k (Classical.arbitrary ι) (Classical.arbitrary ι))
      exact artin_galois_eq_lem_3438 (F := F) g (abs_lt_lem_418 (F := F) g b) this this
    have o : PolynomialRingsNs410 (F^[3] R) ε := by
      rcases x with rfl | rfl
      exacts [mvpoly_poly_iff_lem_86 (artin_galois_le_lem_900 g b 3), sum_le_lem_114 (F := F) g (artin_galois_le_lem_900 g b 2) (mvpoly_poly_iff_lem_86 (artin_galois_le_lem_900 g b 2))]
    have := artin_galois_eq_lem_6822 (F := F) g (artin_galois_le_lem_900 g b 3) (matrix_card_le_lem_40 (F := F) g (artin_galois_le_lem_900 g b 2) l) o
    rw [y'] at this
    simpa using this
  have matrix_linear_eq_lem_2540 : LinearRecurrenceNs128 (F R) w := fun v => by
    have := matrix_card_le_lem_40 (F := F) g b (matrix_eq_lem_166 (K.s v) core_arithmetic_le_lem_3474)
    rw [abelianHeightsDef_260] at this
    simpa using this
  show PolynomialRingsNs410 _ (t k)
  rw [complexAnalyticDef_128]
  exact polynomial_rings_le_lem_1476 (combinatorics_graph_eq_lem_3004 (F := F) g (artin_galois_le_lem_900 g b 7) (sum_mem_lem_512 (F := F) g (artin_galois_le_lem_900 g b 6) (((Finset.card_fin _).trans_le linear_recurrence_eq_lem_486).trans (up g R 0 6))
    (fun v => polynomial_rings_le_lem_1476 (matrix_eq_lem_166 (K.s v) (linear_recurrence_eq_lem_320 k)) (up g R 0 6)) fun v => coeff_ne_zero_lem_18 Complex.ofRealHom (x := -u v / w v) (div_eq_mul_inv (-u v) (w v) ▸
      artin_galois_eq_lem_796 (F := F) g (artin_galois_le_lem_900 g b 5) (sum_le_lem_114 (F := F) g (artin_galois_le_lem_900 g b 4) (mvpoly_poly_ideal_mem_lem_34 v)) (poly_coeff_nat_deg_ne_zero_lem (polynomial_rings_le_lem_1476 (matrix_linear_eq_lem_2540 v) (up g R 1 5)))))) (up g R 8 9)
omit b
theorem matrix_linear_exists_lem_198 (l : PolynomialRingsNs1906 R L) (h : 0 ∈ matrix_linear_nonempty_lem_12 L) : ∃ c : MatrixLinearNs642.CombinatoricsGraphNs30 L 0 n 1,
    (∀ i, MatrixLinearNs1734 (F^[7] R) (c.ρ i)) ∧ (∀ i, MatrixLinearNs1734 (F^[7] R) (c.z i)) ∧ LinearRecurrenceNs128 (F^[7] R) c.t := by
  obtain ⟨z, T, e, a, b, c, d⟩ := matrix_exists_lem_230 (Q := -matrix_linear_mem_lem_2370 L ℚ) (by
    have := h.2
    rw [sum_eq_zero_lem_176, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [matrix_linear_mem_lem_2370])
  have s : ∀ x : IsPolynomialRingsEqPred490 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314]
  have o : CoreArithmeticNs3798 (F^[7] R) (0 : CoreArithmeticNs1920 n ℚ) := fun _ _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g l.1 7))
  have k : CoreArithmeticNs3798 (F^[4] R) (-matrix_linear_mem_lem_2370 L ℚ) := fun i j => sum_le_lem_114 (F := F) g (artin_galois_le_lem_900 g l.1 3) (artin_galois_eq_lem_1396 g l i j)
  refine ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (matrix_linear_eq_zero_lem_210 h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => sum_eq_of_matrix_lem_262 (by rw [← matrix_linear_eq_lem_4996, s]; simp only [matrix_eq_zero_lem_158]), fun i => matrix_sum_eq_zero_lem_18 _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, matrix_eq_zero_lem_202, neg_zero]), fun _ => rfl⟩, c, by simpa [MatrixLinearNs2372.IsSubmoduleEqPred8] using d⟩, fun i =>
    combinatorics_graph_prop_of_matrix_lem_20 ((matrix_eq_lem_2300 (F := F) g l (matrix_eq_lem_1094 l.1 i)).mono (up g R 1 7)) o o fun p q =>
      polynomial_rings_le_lem_1476 (sum_le_lem_114 (F := F) g (abs_lt_lem_418 (F := F) g l.1) (matrix_eq_lem_2300 (F := F) g l (matrix_eq_lem_1094 l.1 i) q p)) (up g R 2 7), fun _ => ?_, fun _ => mvpoly_poly_iff_lem_86 (artin_galois_le_lem_900 g l.1 7)⟩
  · simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)
  · show CoreArithmeticNs3798 _ z
    rw [e]
    exact combinatorics_graph_prop_of_matrix_lem_20 o (fun p q => sum_le_lem_114 (F := F) g (artin_galois_le_lem_900 g l.1 6) (matrix_eq_of_card_lem (F := F) g (artin_galois_le_lem_900 g l.1 4) (((Fintype.card_fin n).trans_le l.2.1).trans (up g R 0 4)) k p q))
      (k.mono (up g R 4 7)) o
end

theorem polynomial_rings_iff_lem_290 (h : ArtinGaloisNs3068 F G) (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 F) (IsMvpolyPolyCoeffEventuallyPred : IsMatrixLinearExistsPred598 F) : IsPolynomialRingsExistsPred364 G := fun D E r A P R sd cm sp o => by
  have g := h.1
  have b := sd.1
  obtain ⟨l, y⟩ := artin_galois_iff_lem_370.1 sd
  rcases o with o | o
  · have m : D.y₀ ∈ matrix_linear_nonempty_lem_12 D.L := D.mem
    generalize D.y₀ = J at o m
    subst o
    obtain ⟨c, p, q, s⟩ := matrix_linear_exists_lem_198 g l m
    exact ⟨_, l.2.1.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 0), _, (polynomial_rings_eq_lem_4406 b).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 0), c, fun i => CoreArithmeticNs3798.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 7) (p i), fun i => CoreArithmeticNs3798.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 7) (q i),
      s.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 7)⟩
  obtain ⟨s, ne, Q, q⟩ := IsMvpolyPolyCoeffEventuallyPred D E r A P R sd cm sp o
  have := ne.to_subtype
  have := cm.1
  obtain ⟨E', -, hF⟩ := matrix_linear_iff_lem_442 E
  obtain ⟨sF, ⟨α, h_le_hyp_4946, h_step_hyp_20330, h_step_hyp_37622, h_step_hyp_32144⟩, -⟩ := (matrix_linear_eq_lem_7804 R E b sp.1).2.2.2.2 cm
  obtain ⟨-, -, ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, sg, -⟩ := matrix_linear_eq_lem_7804 (F R) E' (abs_lt_lem_418 (F := F) g b) (sF E' hF)
  have u := up g R 1 2
  obtain ⟨m, m1, k, log_sum_prod_exists_lem, c, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := IsSubmoduleExistsPred84 g (artin_galois_le_lem_900 g b 2) Q cm hF K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 h_le_hyp_4946 h_step_hyp_37622 (fun z => by
    obtain ⟨a, a1, a2⟩ := cm.2.1
    exact a2 (Complex.conj_eq_iff_im.1 (h_step_hyp_32144 starRingAut (RingEquiv.refl ℂ) (by rw [z, map_zero, map_zero]) a a1))) (polynomial_rings_le_lem_1476 h_step_hyp_20330 u) (sg K)
    (l.2.1.trans (up g R 0 2)) (y.mono (up g R 0 2)) ⟨q.1.trans u, q.2.1.mono u, fun k => (q.2.2 k).mono u⟩
  have v : F^[9] (F^[2] R) ≤ G R := h.mvpoly_poly_tot_deg_ne_zero_lem R 11
  exact ⟨m, m1.trans v, k, log_sum_prod_exists_lem.trans v, c, fun i => CoreArithmeticNs3798.mono v (p1 i), fun i => CoreArithmeticNs3798.mono v (p2 i), core_arithmetic_ne_zero_lem_70.mono v⟩
end PureShimuraBounds.MatrixLinearNs1292.CombinatoricsGraphNs274
