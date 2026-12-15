import Proofs.ArtinGalois.ArtinGaloisNs1548ArtinGaloisNs1956
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open Matrix Complex NumberField
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
variable {g M : ℕ}

def ArtinGaloisNs1226 (k : AlgClosureLoc10) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem abelian_heights_exists_of_prime_val_lem (M0 : 0 < M) (k : AlgClosureLoc10) [NumberField k] (c₀ : MatrixLinearNs1568 g M) (y : MatrixLinearNs1568 g M → k) (core_arithmetic_le_lem_1694 : y c₀ = 1)
    (T₀ : Finset (MatrixLinearNs1568 g M)) (hT₀ : IsCardExistsPred94 T₀) (MatrixLinearNs2180 : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (PolynomialRingsNs498 : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (polynomial_rings_eq_lem_5384 : ArtinGaloisNs1728 O σ)
    (c₂ : MatrixLinearNs1568 g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, ArtinGaloisNs1956 k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : MatrixLinearNs1568 g M → Fin A) (c₁ : MatrixLinearNs1568 g M), ArtinGaloisNs2232 k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, ArtinGaloisNs1226 k (y c / y c') A p) := by
  classical
  have : Nonempty (MatrixLinearNs1568 g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have sumDef_200 : y c' ≠ 0 := fun e => by simpa [e, core_arithmetic_le_lem_1694] using hc' c₀
  refine ⟨c', sumDef_200, ?_⟩
  have log_eventually_fld : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [core_arithmetic_le_lem_1694]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (MatrixLinearNs2180 c hc) sumDef_200
  obtain ⟨u, hu⟩ : ∃ u : MatrixLinearNs1568 g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at log_eventually_fld mem u0 ⊢
  by_cases good : ∀ b : ArtinGaloisFramesNs g, ∃ c, ArtinGaloisNs950 b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := abelian_heights_exists_lem_132 M0 _ good
    obtain ⟨c₁, IsMatrixLinearLePred76⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, polynomial_rings_eq_lem_5384, fun _ => rfl, un,
      mem, IsMatrixLinearLePred76⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := IsMatrixLinearLePred76 c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [log_eventually_fld]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (val_iff_lem_312 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, h_eq_hyp_8246, h_step_hyp_35446, IsMatrixLinearLePred76, ord⟩ := deriv_norm_eventually_lem _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases matrix_linear_mem_of_mvpoly_poly_lem_134 : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134
    exact .inr ⟨c, c0, pp, _, π, wp, h_step_hyp_35446, (ha c c0).le.trans (pow_le_pow_right_of_le_one' h_step_hyp_35446.le hc)⟩
  left
  push Not at matrix_linear_mem_of_mvpoly_poly_lem_134
  have pos : ∀ c, ArtinGaloisNs950 b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (val_iff_lem_312 (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have matrix_linear_eq_lem_13958 : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, PolynomialRingsNs498⟩ else ⟨a c, matrix_linear_mem_of_mvpoly_poly_lem_134 c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, PolynomialRingsNs498⟩ else ⟨a c, matrix_linear_mem_of_mvpoly_poly_lem_134 c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, h_eq_hyp_8246, h_step_hyp_35446, IsMatrixLinearLePred76, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (matrix_linear_eq_lem_13958 c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (matrix_linear_eq_lem_13958 c c0).symm
  · exact (ha c c0).trans (congrArg _ (matrix_linear_eq_lem_13958 c c0).symm)

def cont_mem_lem_4 (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def abelianHeightsDef_598 (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (cont_mem_lem_4 q P ^ q * q)
def IsAbelianHeightsLePred110 (q P : ℕ) : ℕ := 3 * P * abelianHeightsDef_598 q P + cont_mem_lem_4 q P + P

theorem matrix_det_eq_lem_112 {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (CoreArithmeticNs3418 : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ CoreArithmeticNs3418 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem abelian_heights_eq_lem_2776 : IsArtinGaloisEqPred1830 := by
  intro hC h1 h2 matrix_eq_zero_lem_168 hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, log_height_finrank_ne_zero_lem_6⟩ := log_height_finrank_ne_zero_lem_6 hC hH h1 matrix_eq_zero_lem_168 hT lv
  obtain ⟨c2, log_height_finrank_exists_lem_10⟩ := log_height_finrank_exists_lem_10 hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (MatrixLinearNs1568 g M) = q := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_1446 : PolynomialRingsNs1260 (cont_mem_lem_4 q) := (((PolynomialRingsNs1260.const 3).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).mul (PolynomialRingsNs1260.const _)).add (PolynomialRingsNs1260.const 1)
  have matrix_linear_eq_lem_1198 : PolynomialRingsNs1260 (abelianHeightsDef_598 q) := ((PolynomialRingsNs1260.const q).mul ((PolynomialRingsNs1260.const _).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul (PolynomialRingsNs1260.const q)))).add
    ((PolynomialRingsNs1260.const q).mul ((polynomial_rings_eq_lem_1446.pow q).mul (PolynomialRingsNs1260.const q)))
  have polynomial_rings_eq_lem_3520 : PolynomialRingsNs1260 (IsAbelianHeightsLePred110 q) := ((((PolynomialRingsNs1260.const 3).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).mul matrix_linear_eq_lem_1198).add polynomial_rings_eq_lem_1446).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  obtain ⟨c, hc⟩ := (matrix_linear_eq_lem_1198.add (PolynomialRingsNs1260.const 1)).mul (polynomial_rings_eq_lem_3520.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 core_arithmetic_prop_lem_2620 n0 hy matrix_det_le_of_cont_lem hden BinaryPolynomial PolynomialRingsNs498 AP hk hN hQ => or_iff_not_imp_left.2 fun deriv_norm_integral_le_lem => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (abelian_heights_eq_lem_404 matrix_det_le_of_cont_lem.1)).2.2.2.1 N).1 hden
  have hc' : ((abelianHeightsDef_598 q P : ℝ) + 1) * (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P BinaryPolynomial
  have PQ : P ≤ IsAbelianHeightsLePred110 q P := Nat.le_add_left _ _
  have mvpolyPolyDef_588 : cont_mem_lem_4 q P ≤ IsAbelianHeightsLePred110 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ IsAbelianHeightsLePred110 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < cont_mem_lem_4 q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have CoreArithmeticNs2152 : (0 : ℝ) ≤ (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ abelianHeightsDef_598 q P * (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (IsAbelianHeightsLePred110 q P : ℝ) ^ c1 ≤ (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ CoreArithmeticNs1878 (Nat.le_add_right _ _)
  have t2 : (IsAbelianHeightsLePred110 q P : ℝ) ^ c2 ≤ (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ CoreArithmeticNs1878 (Nat.le_add_left _ _)
  have matrix_linear_eq_lem_762 : ∀ c, y c ≠ 0 ↔ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, artin_galois_eq_lem_56, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = artin_galois_eq_lem_56 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, artin_galois_eq_lem_56, artin_galois_eq_lem_56, artin_galois_eq_lem_56, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, MatrixLinearNs2180⟩ : ∃ T₀, IsCardExistsPred94 T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_step_hyp_14498⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ core_arithmetic_prop_lem_2620.1
    exact ⟨T, (h_step_hyp_14498 T).1 hT, fun c hc => (matrix_linear_eq_lem_762 c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := SchemesCurvesNs32 (ι := (MatrixLinearNs1568 g M × Finset (MatrixLinearNs1568 g M) × (k →+* ℂ) × MatrixLinearNs1568 g M) ⊕
      (MatrixLinearNs1568 g M × (MatrixLinearNs1568 g M → Fin (cont_mem_lem_4 q P)) × MatrixLinearNs1568 g M) ⊕ MatrixLinearNs1568 g M × MatrixLinearNs1568 g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ ArtinGaloisNs1956 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ ArtinGaloisNs2232 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => ArtinGaloisNs1226 k (y i.2 / y i.1) (cont_mem_lem_4 q P) p))
    (Sum.elim (fun _ => Height.logHeight y / IsAbelianHeightsLePred110 q P + (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / IsAbelianHeightsLePred110 q P + (IsAbelianHeightsLePred110 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / cont_mem_lem_4 q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, polynomial_rings_eq_lem_5384, c₂, mv⟩ := hQ p hp
      obtain ⟨c', sumDef_200, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := abelian_heights_exists_of_prime_val_lem (polynomial_rings_lt_lem_236 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ MatrixLinearNs2180 _ p A1 pp pM O σ vp polynomial_rings_eq_lem_5384 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), sumDef_200, h⟩, ⟨.inr (.inl (c', a, c₁)), sumDef_200, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((log_height_finrank_ne_zero_lem_6 τ k c' _ 𝔥 N (IsAbelianHeightsLePred110 q P) v T φ c₁ s _ core_arithmetic_prop_lem_2620 ((matrix_linear_eq_lem_762 c').1 (hs p hp).1) (yr c') matrix_det_le_of_cont_lem hpr (BinaryPolynomial.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => deriv_norm_integral_le_lem (core_arithmetic_le_lem_6308 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((log_height_finrank_exists_lem_10 τ k c' _ 𝔥 N (IsAbelianHeightsLePred110 q P) v (fun c => a c) c₁ s _ core_arithmetic_prop_lem_2620 ((matrix_linear_eq_lem_762 c').1 (hs p hp).1) (yr c') matrix_det_le_of_cont_lem hpr
          (BinaryPolynomial.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (MatrixLinearNs2180 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans mvpolyPolyDef_588) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => deriv_norm_integral_le_lem (core_arithmetic_le_lem_6308 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (cont_mem_lem_4 q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have mvpoly_poly_eq_lem_1986 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (cont_mem_lem_4 q P ^ q * q) : ℕ) : ℝ) ≤ abelianHeightsDef_598 q P :=
    Nat.cast_le.2 (by unfold abelianHeightsDef_598; gcongr)
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (add_nonneg (div_nonneg h0 (zero_le_one.trans CoreArithmeticNs1878)) CoreArithmeticNs2152)
  have polynomial_rings_eq_lem_3516 := matrix_det_eq_lem_112 (n := abelianHeightsDef_598 q P) h0 P0 (zero_lt_one.trans_le CoreArithmeticNs1878)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have polynomial_rings_exists_lem_690 := matrix_det_eq_lem_112 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have core_arithmetic_le_lem_4402 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 PolynomialRingsNs498) (Nat.cast_le.2 AP)
  have val_fld_2500 := div_nonneg h0 P0.le
  linarith
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
