import Proofs.PolynomialRings.CoreArithmeticNs4000PolynomialRingsExists
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex

theorem complex_analytic_prop_lem_116 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ absDef_314 g, ∃ τ' ∈ absDef_314 g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : artinGaloisDef_1040 g → ℤ, σ (mvpolyPolyDef_720 τ fun i => (y i : ℚ) / L) = κ * mvpolyPolyDef_720 τ' fun i => (((matrix_linear_le_lem_12 g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : IsMatrixLinearExistsPred524 g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have h_finrank_le_hyp_46 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have h_step_hyp_19708 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_finrank_le_hyp_46 h) 2)
  have val_fld_5668 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => matrix_linear_eq_lem_5910 σ (hL2 n)
  have : ∀ n, ∃ t ∈ absDef_314 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ complexAnalyticDef_22 (artinGaloisDef_1040 g) →
      σ (artinGaloisDef_1422 τ y) = s * artinGaloisDef_1422 t (polynomial_rings_eq_of_matrix_lem_166 (matrix_linear_le_lem_12 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [core_arithmetic_eq_lem_11898, core_arithmetic_eq_lem_11898, ← matrix_eq_lem_1022, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs core_arithmetic_eq_lem_15176 using this
  have : ∀ n, ∃ δ : AbelianHeightsNs14 g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ MatrixLinearNs774 (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, artinGaloisDef_1422 (t (n + 1)) y = κ * artinGaloisDef_1422 (t n) (polynomial_rings_eq_of_matrix_lem_166 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := matrix_linear_eq_lem_5910 σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ complexAnalyticDef_22 (artinGaloisDef_1040 g) → σ (artinGaloisDef_1422 τ (polynomial_rings_eq_of_matrix_lem_166 (matrix_linear_le_lem_12 g k') *ᵥ z)) = s m * artinGaloisDef_1422 (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (polynomial_rings_prop_lem_1842 (hL2 n) (polynomial_rings_eq_lem_3752 (hL2 m) (h_step_hyp_19708 hm) (hk m)) hk').matrix_linear_exists_of_matrix_lem_40 dvd_rfl hz
        rw [core_arithmetic_eq_lem_15176 m _ (complex_analytic_mem_of_matrix_lem_2 _ (complex_analytic_mem_lem_70 (h_finrank_le_hyp_46 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (schemesCurvesDef_320 l1 (ht m)).convex_measure_exists_lem_240 hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, core_arithmetic_eq_lem_6676, core_arithmetic_eq_lem_6676, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (polynomial_rings_mem_lem_224 (hL n) _), a (n + 1) n.le_succ _ (polynomial_rings_mem_lem_224 (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := core_arithmetic_ne_zero_lem_298 l1 sqrtNormIntegralDef γ (ht (n + 1)) (core_arithmetic_eq_lem_2592 l1 (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ))
    rw [← e] at h
    have mvpoly_poly_submodule_exists_lem_6 := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ with c | c
    · exact ⟨γ.1, mvpoly_poly_submodule_exists_lem_6, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using mvpoly_poly_submodule_exists_lem_6, matrix_zmod_iff_lem_18.2 (by rw [map_neg, matrix_zmod_iff_lem_18.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, core_arithmetic_eq_lem_12048, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → AbelianHeightsNs14 g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have PolynomialRingsNs244 : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, artinGaloisDef_1422 (t n) y = c * artinGaloisDef_1422 (t 0) (polynomial_rings_eq_of_matrix_lem_166 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → AbelianHeightsNs14 g ℤ := fun n => P n * matrix_linear_le_lem_12 g (k n)
  have v1 : ∀ a b, a ≤ b → MatrixLinearNs774 (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : rho (2 * Lv a) (P a) = rho (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, matrix_zmod_iff_lem_18.1 ((d2 b).polynomial_rings_eq_lem_88 (Nat.mul_dvd_mul_left 2 (h_finrank_le_hyp_46 h))), map_one, mul_one]
    have h2 := (matrix_eq_of_zmod_lem_12 (g := g) (zmod_eq_lem_1032 (hL2 a) ((hk a).symm.trans (polynomial_rings_eq_lem_3752 (hL2 b) (h_step_hyp_19708 h) (hk b))))).polynomial_rings_eq_lem_88 (val_fld_5668 a)
    rw [matrix_zmod_iff_lem_18, map_mul, map_mul, h1, matrix_zmod_iff_lem_18.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ complexAnalyticDef_22 (artinGaloisDef_1040 g) → σ (artinGaloisDef_1422 τ y) = s 0 * artinGaloisDef_1422 (t 0) (polynomial_rings_eq_of_matrix_lem_166 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := PolynomialRingsNs244 n
    have a : ∀ y, (Lv n : ℂ) • y ∈ complexAnalyticDef_22 (artinGaloisDef_1040 g) → σ (artinGaloisDef_1422 τ y) = s n * c * artinGaloisDef_1422 (t 0) (polynomial_rings_eq_of_matrix_lem_166 (v n) *ᵥ y) := fun y hy => by
      rw [core_arithmetic_eq_lem_15176 n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [core_arithmetic_eq_lem_6676, ← map_ne_zero σ] at h0
    have hy := polynomial_rings_mem_lem_224 hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).matrix_linear_exists_of_matrix_lem_40 (N := M) (by simp [Lv]) hy
    have a1 := core_arithmetic_eq_lem_15176 0 _ (complex_analytic_mem_lem_70 (hML 0) hy)
    have a2 := a _ (complex_analytic_mem_lem_70 (hML n) hy)
    rw [← one_mul (matrix_linear_le_lem_12 g (k 0)), ← P0, e, (schemesCurvesDef_320 l1 (ht 0)).convex_measure_exists_lem_240 (complex_analytic_mem_of_matrix_lem_2 _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let primeDef_258 : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have core_arithmetic_le_lem_4728 : ∀ N, 0 < N → N ∣ 2 * Lv (primeDef_258 N) := fun N hN => by
    simp only [primeDef_258]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (primeDef_258 N), core_arithmetic_iff_lem_432.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (primeDef_258 N),
    polynomial_rings_eq_lem_3752 (hL2 _) ((core_arithmetic_le_lem_4728 N hN).trans (val_fld_5668 _)) (hk _), matrix_zmod_iff_lem_18.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (complex_analytic_mem_lem_70 ?_ hy)⟩, k 0, by simp [primeDef_258, v, P0, matrix_linear_le_lem_12], ?_⟩
  · rcases le_total (primeDef_258 N) (primeDef_258 N') with h | h
    · exact (v1 _ _ h).polynomial_rings_eq_lem_88 (core_arithmetic_le_lem_4728 N (Nat.pos_of_dvd_of_pos b a))
    · exact matrix_zmod_iff_lem_18.2 (matrix_zmod_iff_lem_18.1 ((v1 _ _ h).polynomial_rings_eq_lem_88 (b.trans (core_arithmetic_le_lem_4728 N' a)))).symm
  · calc _ = (matrix_linear_le_lem_12 g (k (primeDef_258 N)))ᵀ * ((P (primeDef_258 N))ᵀ * J (Fin g) ℤ * P (primeDef_258 N)) * matrix_linear_le_lem_12 g (k (primeDef_258 N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(PolynomialRingsNs244 _).1, polynomial_rings_lt_lem_142]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (core_arithmetic_le_lem_4728 N' a)))
  · have := polynomial_rings_eq_lem_3752 (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (val_fld_5668 0)) (hk 0)
    exact_mod_cast this


end MatrixLinearNs2372.CoreArithmeticNs4000

namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem complex_analytic_prop_lem_106 (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820) (val_fld_6094 : IsComplexAnalyticMemPred20) (matrix_linear_le_lem_2088 : PolynomialRingsNs1402) (conn : IsConvexMeasureExistsPred152) (core_arithmetic_eq_lem_15440 : IsMatrixLinearEventuallyPred34) {g M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hL : ConvexMeasureCellNs8 g M 𝒯) : IsMatrixLinearExistsPred248 g M := by
  classical
  rintro τ c₀ ⟨artin_galois_prop_lem_1672, hs, t1, core_arithmetic_eq_lem_1284, coeff_ne_zero_of_val_lem⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (mvpolyPolySuppDef_10 (τ t)) = τ t := fun t ht => (core_arithmetic_eq_lem_9840 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, mvpolyPolySuppDef_10 (τ t) ∈ ArtinGaloisNs2080 g := fun t ht => by
    show sym _ ∈ absDef_314 g
    rw [hsym t ht]
    exact hs t ht
  have matrix_eq_zero_lem_168 : ∀ t ∈ ball (0 : ℂ) 1, IsAbsExistsPred380 (mvpolyPolySuppDef_10 (τ t)) = artinGaloisDef_132 (τ t) := fun t ht => by
    unfold IsAbsExistsPred380
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => mvpolyPolySuppDef_10 (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (artin_galois_prop_lem_1672 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (mvpolyPolySuppDef_10 (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_32212, matrix_linear_eq_of_mvpoly_poly_lem_12, s, hind, hdim⟩ := core_arithmetic_eq_lem_15440 g _ U (fun t => mvpolyPolySuppDef_10 (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h core_arithmetic_eq_lem_1284
    exact coeff_ne_zero_of_val_lem (by rw [← hsym _ core_arithmetic_eq_lem_1284, ← hsym _ hz]; exact congrArg sym this))
  have h3 := matrix_linear_le_lem_2088 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_step_hyp_32212 (val_fld_6094 g 𝔫).1 matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨𝔫, ⟨hs 0 hz, mvpoly_poly_submodule_exists_lem_6, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← matrix_eq_zero_lem_168 0 hz]
    exact h_step_hyp_32212 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← matrix_eq_zero_lem_168 0 hz, ← matrix_eq_zero_lem_168 t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_lem_864 s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_lem_864 s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (IsAbsExistsPred380 (mvpolyPolySuppDef_10 (τ 0))) = norm_sum_le_lem (τ 0) := by rw [sum_eq_lem_2214, IsAbsExistsPred380, hsym 0 hz]
    unfold finrankDef_12 matrixLinearDef_666
    rw [← h5]
    beta_reduce at hdim
    omega


end MatrixLinearNs2372.MatrixLinearNs1428
