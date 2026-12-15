import Proofs.CoreArithmetic.CoreArithmeticNs4000CoreArithmeticEqPart2
import Proofs.PolynomialRings.CoreArithmeticNs4000Matrix724
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def IsPolynomialRingsExistsPred482 : Prop := ∀ g, ConvexMeasureNs412 fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ absDef_314 g, ∃ τ' ∈ absDef_314 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : artinGaloisDef_1040 g → ℤ, σ (mvpolyPolyDef_720 τ fun i => (y i : ℚ) / L) =
      κ * mvpolyPolyDef_720 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : AbelianHeightsNs14 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem polynomial_rings_eq_lem_3752 {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := zmod_lt_lem_6 h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem zmod_eq_lem_358 (a b : ℤ) : matrix_linear_le_lem_12 g a * matrix_linear_le_lem_12 g b = matrix_linear_le_lem_12 g (a * b) := by simp [matrix_linear_le_lem_12, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem matrix_eq_of_zmod_lem_12 {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : MatrixLinearNs774 N (matrix_linear_le_lem_12 g a) (matrix_linear_le_lem_12 g b) := by
  have : rho N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = rho N (b • 1) := by rw [matrix_zmod_iff_lem, matrix_zmod_iff_lem, h]
  rw [matrix_zmod_iff_lem_18]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem polynomial_rings_lt_lem_142 (k : ℤ) : (matrix_linear_le_lem_12 g k)ᵀ * J (Fin g) ℤ * matrix_linear_le_lem_12 g k = k • J (Fin g) ℤ := by
  simp [matrix_linear_le_lem_12, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem polynomial_rings_prop_lem_1842 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : MatrixLinearNs774 N (matrix_linear_le_lem_12 g k * matrix_linear_le_lem_12 g k') 1 := by
  rw [zmod_eq_lem_358, ← polynomial_rings_lt_lem_178]
  have := zmod_lt_lem_6 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact matrix_eq_of_zmod_lem_12 (zmod_eq_lem_1032 hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem core_arithmetic_eq_lem_12048 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℂ) : artinGaloisDef_1422 τ (-y) = artinGaloisDef_1422 τ y := by
  rw [artinGaloisDef_1422, artinGaloisDef_1422, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem core_arithmetic_eq_lem_6676 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = artinGaloisDef_1422 τ ((M : ℂ)⁻¹ • submoduleDef_248 fun i => (c i : ℕ)) := by
  rw [← core_arithmetic_eq_lem_11898, matrix_linear_eq_zero_of_mvpoly_poly_lem_124]; simp
theorem polynomial_rings_mem_lem_224 {M : ℕ} (hM : 0 < M) (m : artinGaloisDef_1040 g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • submoduleDef_248 m ∈ complexAnalyticDef_22 (artinGaloisDef_1040 g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact matrix_mem_lem_242 m

theorem polynomial_rings_eq_lem_2960 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (hB : IsConvexMeasureEqPred2) (hC : IsPolynomialRingsExistsPred482) : IsArtinGaloisExistsPred268 := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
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

theorem polynomial_rings_exists_lem_482 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (h1 : IsArtinGaloisExistsPred268) (τ τ' : ArtinGaloisNs1088 g) (u : ℕ → AbelianHeightsNs14 g ℤ) (h : SchemesCurvesNs244 σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : ArtinGaloisNs1088 g) (hτ₁ : τ₁ ∈ absDef_314 g) : ∃ τ₁' u₁, SchemesCurvesNs244 σ τ₁ τ₁' u₁ ∧ TensorLiouvilleNs68 N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := sum_eq_lem_20 (schemesCurvesDef_320 l1 h.src) (schemesCurvesDef_320 l1 h.src) (schemesCurvesDef_320 l1 m.tgt) (schemesCurvesDef_320 l1 h.tgt)
    (core_arithmetic_iff_lem_432.1 m).2.2 (core_arithmetic_iff_lem_432.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace mvpoly_poly_eq_lem_1986 : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using mvpoly_poly_eq_lem_1986
  obtain ⟨w, submodule_eq_lem_196, hw⟩ := (core_arithmetic_iff_lem_432.1 m).2.2.core_arithmetic_eq_lem_90 (schemesCurvesDef_320 l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (submodule_eq_lem_196.trans (core_arithmetic_iff_lem_432.1 h).2.2).val
  have hχ := linear_recurrence_eq_of_matrix_lem (schemesCurvesDef_320 l1 m.tgt) (schemesCurvesDef_320 l1 h.tgt) mvpoly_poly_eq_lem_1986 (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : MatrixLinearNs774 (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := matrix_zmod_iff_lem_18.2 (by
      rw [map_mul, ← mul_one (u _), matrix_zmod_iff_lem_18.1 (polynomial_rings_eq_lem_4406 _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, complexAnalyticDef_58⟩ := this.matrix_linear_exists_of_matrix_lem_40 dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [complexAnalyticDef_58, (schemesCurvesDef_320 l1 h.tgt).convex_measure_exists_lem_240 (complex_analytic_mem_of_matrix_lem_2 _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef g).1 _ _ _ _ _ _ _ m₁ (core_arithmetic_eq_lem_4440 l1 sqrtNormIntegralDef ⟨B, SymplecticGroup.mem_iff'.2 mvpoly_poly_eq_lem_1986⟩ m₁.tgt hχ),
    matrix_zmod_iff_lem_18.2 ?_⟩
  have a := (matrix_eq_of_zmod_lem_12 (g := g) (zmod_eq_lem_1032 hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).polynomial_rings_eq_lem_88 hd
  rw [← mul_one (u N), matrix_zmod_iff_lem_18.1 (polynomial_rings_eq_lem_4406 N hN), map_mul, map_mul, matrix_zmod_iff_lem_18.1 (m.core_arithmetic_ne_zero_lem_468 N _ hM2 hd), matrix_zmod_iff_lem_18.1 (m₁.core_arithmetic_ne_zero_lem_468 N _ hM2 hd),
    e, e₁]
  exact congrArg _ (matrix_zmod_iff_lem_18.1 a)

theorem core_arithmetic_eq_lem_23850 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℚ) (m : artinGaloisDef_1040 g → ℤ) : mvpolyPolyDef_720 τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * mvpolyPolyDef_720 τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + submoduleDef_248 m := by ext i; simp [complex_analytic_eq_lem_268]
  rw [sum_eq_lem_1106, sum_eq_lem_1106, this, matrix_linear_eq_lem_2644, polynomial_rings_prop_of_mvpoly_poly_lem_412, ← artin_galois_eq_lem_10166, matrix_linear_eq_lem_11714]
  congr 2
  simp only [dotProduct, complex_analytic_eq_lem_268, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem polynomial_rings_le_lem_1698 (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (artinGaloisDef_872 M : Set (ArtinGaloisNs1088 g → ℂ)) ⊆ artinGaloisDef_872 M' ∧ artin_galois_exists_of_submodule_lem g M' ≤ artin_galois_exists_of_submodule_lem g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : MatrixLinearNs1568 g M → MatrixLinearNs1568 g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * e) τ ∘ φ = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ := fun τ => by
    ext c; simp only [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end MatrixLinearNs2372.CoreArithmeticNs4000
