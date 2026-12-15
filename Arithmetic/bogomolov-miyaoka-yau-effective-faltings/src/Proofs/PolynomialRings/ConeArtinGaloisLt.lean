import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm PolynomialRingsNs966 MatrixLinearNs110

private theorem artin_galois_lt_lem_650 {G : ℕ → ℕ} (h : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h.2 b)

private theorem polynomial_rings_le_lem_930 {G : ℕ → ℕ} (h : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b :=
  calc x * y ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

private theorem polynomial_rings_le_lem_778 {G : ℕ → ℕ} (h : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (Function.id_le_iterate_of_id_le (fun c => (artin_galois_lt_lem_650 h c).le) k b)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ K : Type} [CommRing K] {t : σ → K} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, ht⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, ht⟩

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hg

private theorem polynomial_rings_le_lem_1326 {Q : System} {g g' : ℕ} (h : Q.PolynomialRingsNs10 g) (hg : g ≤ g') : Q.PolynomialRingsNs10 g' :=
  ⟨h.1.trans hg, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 i).1 hg, fun S => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2 i).2 S).1 hg,
    witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2 i).2 S).2 hg⟩⟩⟩

private theorem matrix_linear_prop_lem_1156 {n g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : CoreArithmeticNs2844 g z) (hg : g ≤ g') :
    CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => artin_galois_prop_lem_3028 (hw l) hg, hgen⟩

private theorem artin_galois_prop_lem_1888 {n r s s' : ℕ} {X : CoreArithmeticNs2252 n} {e : Fin r → X.K} (h : X.ConvexMeasureNs1988 s e) (hs : s ≤ s') :
    X.ConvexMeasureNs1988 s' e :=
  ⟨h.1.trans hs, fun i => artin_galois_prop_lem_3028 (h.2 i) hs⟩

private theorem matrix_linear_prop_lem_1478 {Q : System} {n s s' : ℕ} {X : CoreArithmeticNs2252 n} {x : Fin Q.N → X.K} (h : Q.SchemesCurvesNs180 X s x)
    (hs : s ≤ s') : Q.SchemesCurvesNs180 X s' x := by
  obtain ⟨hQ, mvpoly_poly_submodule_exists_lem_6, ⟨matrix_linear_exists_lem_288, h_step_hyp_47738, hc, hp₀, hτ⟩, hz⟩ := h
  refine ⟨polynomial_rings_le_lem_1326 hQ hs, matrix_linear_prop_lem_1156 mvpoly_poly_submodule_exists_lem_6 hs, ⟨matrix_linear_exists_lem_288, h_step_hyp_47738, hc.trans (by exact_mod_cast hs), hp₀, hτ⟩,
    fun z hz' => ⟨artin_galois_prop_lem_1888 (hz z hz').1 hs, fun p hp => ?_⟩⟩
  obtain ⟨a, ha, deriv_coeff_nat_deg_le_lem_6⟩ := (hz z hz').2 p hp
  exact ⟨a, artin_galois_prop_lem_3028 ha hs, deriv_coeff_nat_deg_le_lem_6⟩

private theorem witt_subspace_prop_lem_50 {n s s' : ℕ} {X : CoreArithmeticNs2252 n} {E F : Type} [Field E] [Field F] [Algebra F E] {z : ArtinGaloisDefsNs6 X.K E}
    (h : X.Over z F s) (hs : s ≤ s') : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := h
  exact ⟨hn.trans hs, hτ, r, w, artin_galois_prop_lem_1888 hw hs, hgen, hadj⟩

theorem polynomial_rings_eq_lem_5506 : IsWittSubspaceEqPred1136 := by
  intro hP h_finrank_le_hyp_18 hSM G G' hG h_step_hyp_51402 h_le_hyp_9524 h_step_hyp_41126 g Q hQ hL hF F _ _ IsPolyCoeffNatDegLePred6 x S matrix_linear_exists_lem_288 hS h_step_hyp_58940
  obtain ⟨hbase, -, hnz, -⟩ := hL.point F x matrix_linear_exists_lem_288
  obtain ⟨p₀, hp₀, hx₀⟩ := hnz _ hbase
  have hwt : 0 < Q.wt p₀ := hL.weights.2.2 p₀ hp₀
  have hN : Q.N ≤ g := by have := hQ.1; omega
  obtain ⟨s, n, T, hgs, hnN, h_step_hyp_15608, h_step_hyp_41356, halg⟩ :=
    h_step_hyp_51402 g Q.N F (fun p => Q.pow x p / Q.pow x p₀) hN
  have hs1 : s ≤ G s := (artin_galois_lt_lem_650 hG s).le
  have h_not_hyp_154 : ¬ Exceptional (G (G^[3] s)) fun l => Q.pow x (T l) / Q.pow x p₀ := fun h =>
    h_step_hyp_41356 (abelian_heights_prop_lem_178 h (by
      rw [← Function.iterate_succ_apply' G 3 s]
      exact polynomial_rings_le_lem_778 hG (by norm_num) s))
  obtain ⟨X, E, _, _, _, z, x', h_eq_hyp_8870, h_step_hyp_35106, h_step_hyp_61058, h_step_hyp_20206, h_step_hyp_47454, h_step_hyp_62030, h_step_hyp_44314⟩ :=
    h_le_hyp_9524 s (G^[3] s) n Q F x p₀ T (polynomial_rings_le_lem_1326 hQ hgs) hL matrix_linear_exists_lem_288 hwt hx₀ (hnN.trans (hN.trans hgs))
      (hs1.trans ((artin_galois_lt_lem_650 hG _).le.trans (artin_galois_lt_lem_650 hG _).le)) h_not_hyp_154 halg
  have := h_eq_hyp_8870
  have det_eq_lem_132 : G s ≤ G (G s) := (artin_galois_lt_lem_650 hG (G s)).le
  have h_finrank_le_hyp_156 : finrank ℚ E ≤ G (G s) := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    exact polynomial_rings_le_lem_930 hG (IsPolyCoeffNatDegLePred6.trans (hgs.trans hs1)) h_step_hyp_35106
  obtain ⟨a, b, ha, hb, hfin, hle⟩ := h_step_hyp_41126 (G (G s)) n Q X F E z x' S hL hF (matrix_linear_prop_lem_1478 h_step_hyp_47454 det_eq_lem_132)
    (witt_subspace_prop_lem_50 h_step_hyp_61058 det_eq_lem_132) h_finrank_le_hyp_156 h_step_hyp_20206 hS h_step_hyp_44314 fun v core_arithmetic_eq_lem_15176 hW => h_finrank_le_hyp_18 Q F E x (z.val ∘ x') S hL h_step_hyp_62030 h_step_hyp_58940 v core_arithmetic_eq_lem_15176 hW
  obtain ⟨E₁, _, _, _, a₁, b₁, ha₁, hb₁, h_supp_eq_hyp_34, hle₁⟩ := hSM Q F E x (z.val ∘ x') _ hL h_step_hyp_62030 ⟨a, b, ha, hb, hfin, hle⟩
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, a₁, b₁, ha₁, hb₁, h_supp_eq_hyp_34, hle₁.trans ?_⟩
  have hprime : 0 ≤ primeSum S := (hP.1 F S S).1
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_le_hyp_13138 : (g : ℝ) ≤ (G (G s) : ℝ) := by exact_mod_cast hgs.trans (hs1.trans det_eq_lem_132)
  have hε : (1 : ℝ) / ((G (G s) : ℕ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB : (G (G (G s)) : ℝ) ≤ (G' g : ℝ) := by
    have : G (G (G s)) ≤ G^[99] s := by
      show G^[3] s ≤ _
      exact polynomial_rings_le_lem_778 hG (by norm_num) s
    exact_mod_cast this.trans h_step_hyp_15608
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr

end Arithmetic2.MilnorWood.Cone
