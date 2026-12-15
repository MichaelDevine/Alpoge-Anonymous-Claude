import Proofs.SchemesCurves.SmoothCurveAbelianHeightsNs2

noncomputable section
namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12.CoreArithmeticNs12
open Polynomial IntermediateField KaehlerDifferential

variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W W' : ValuationSubring K} {p q : k[X]}

theorem matrix_linear_eq_lem_4940 (hg : k⟮T⟯ = ⊤) (g : K) :
    ∃ p q : k[X], IsCoprime p q ∧ aeval T q ≠ 0 ∧ g * aeval T q = aeval T p := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k g).1 (hg ▸ mem_top : g ∈ k⟮T⟯)
  by_cases h : aeval T s = 0
  · exact ⟨0, 1, isCoprime_one_right, by simp, by simp [h]⟩
  obtain ⟨p, q, c, hc, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' r s (by rintro rfl; simp at h)
  rw [map_mul, mul_eq_zero, not_or] at h
  exact ⟨p, q, hc.isCoprime, h.2, by rw [map_mul, map_mul, mul_div_mul_left _ _ h.1, div_mul_cancel₀ _ h.2]⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (hW : Over k W) (h : T ∈ W) (p : k[X]) : aeval T p ∈ W := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => Algebra.smul_def (p.coeff i) (T ^ i) ▸ mul_mem (hW _) (pow_mem h _)

theorem val_lt_lem_230 {a b : K} (ha : a ∈ W) (hb : W.valuation b < 1) : W.valuation (a * b) < 1 :=
  (map_mul W.valuation a b).trans_lt ((mul_le_of_le_one_left' ((W.valuation_le_one_iff a).2 ha)).trans_lt hb)

theorem coprime_val_iff_lem (h : g ≠ 0) : g⁻¹ ∈ W ↔ ¬ W.valuation g < 1 := by
  rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 h)), not_lt]

theorem polynomial_rings_mem_of_coprime_lem (hW : Over k W) (h : T ∈ W) (c : IsCoprime p q)
    (e : g * aeval T q = aeval T p) (m : g ∈ W) : (aeval T q)⁻¹ ∈ W := by
  obtain ⟨a, b, hab⟩ := c
  have := congrArg (aeval T) hab
  rw [map_add, map_mul, map_mul, map_one, ← e] at this
  rw [(eq_inv_of_mul_eq_one_left (a := aeval T a * g + aeval T b) (by linear_combination this)).symm]
  exact add_mem (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hW h a) m) (artin_galois_mem_of_mvpoly_poly_lem_90 hW h b)

theorem polynomial_rings_dvd_of_irred_val_lem (hW : Over k W) (h : T ∈ W) (i : Irreducible p) (hp : W.valuation (aeval T p) < 1)
    (hq : W.valuation (aeval T q) < 1) : p ∣ q := by
  by_contra n
  obtain ⟨a, b, hab⟩ := i.coprime_iff_not_dvd.2 n
  have := W.valuation.map_add_lt (val_lt_lem_230 (artin_galois_mem_of_mvpoly_poly_lem_90 hW h a) hp) (val_lt_lem_230 (artin_galois_mem_of_mvpoly_poly_lem_90 hW h b) hq)
  rw [← map_mul, ← map_mul, ← map_add, hab, map_one, map_one] at this
  exact this.false

theorem artin_galois_mem_lem_850 (hW : Over k W) {a : k} (h : W.valuation (T - algebraMap k K a) < 1) : T ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (hW a)

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_94 (hW : Over k W) {a : k} (h : W.valuation (T - algebraMap k K a) < 1)
    (hq : W.valuation (aeval T q) < 1) : q.eval a = 0 :=
  dvd_iff_isRoot.1 (polynomial_rings_dvd_of_irred_val_lem hW (artin_galois_mem_lem_850 hW h) (irreducible_X_sub_C a) (by simpa using h) hq)

theorem polynomial_rings_le_of_irred_val_lem (hg : k⟮T⟯ = ⊤) (hW : Over k W) (h : T ∈ W) (hW' : Over k W') (h' : T ∈ W') (i : Irreducible p)
    (hp : W.valuation (aeval T p) < 1) (hp' : W'.valuation (aeval T p) < 1) : W ≤ W' := fun g m => by
  obtain ⟨r, s, c, hs, e⟩ := matrix_linear_eq_lem_4940 hg g
  rw [(eq_mul_inv_iff_mul_eq₀ hs).2 e]
  refine mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hW' h' r) ((coprime_val_iff_lem hs).2 fun l => ?_)
  obtain ⟨d, rfl⟩ := polynomial_rings_dvd_of_irred_val_lem hW' h' i hp' l
  exact (coprime_val_iff_lem hs).1 (polynomial_rings_mem_of_coprime_lem hW h c e m) (by rw [mul_comm, map_mul]; exact val_lt_lem_230 (artin_galois_mem_of_mvpoly_poly_lem_90 hW h d) hp)

theorem polynomial_rings_eq_lem_5426 (hT : Transcendental k T) (hp : ¬ IsUnit p) :
    ∃ W : ValuationSubring K, Over k W ∧ T ∈ W ∧ W.valuation (aeval T p) < 1 := by
  obtain ⟨W, h, h'⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span {(⟨aeval T p, p, rfl⟩ : (aeval T : k[X] →ₐ[k] K).toRingHom.range)}) fun e => by
      obtain ⟨⟨_, r, rfl⟩, hr⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      exact hp (.of_mul_eq_one r (transcendental_iff_injective.1 hT
        (by rw [map_mul, map_one]; exact congrArg Subtype.val hr)))
  exact ⟨W, fun c => h ⟨C c, by simp⟩, h ⟨.X, by simp⟩,
    W.mem_nonunits_iff.1 (h' ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩

theorem core_arithmetic_iff_lem_744 (h : T ∉ W) : W.valuation T⁻¹ < 1 := by
  by_contra n
  exact h (by simpa using (coprime_val_iff_lem (inv_ne_zero (a := T) (by rintro rfl; exact h W.zero_mem))).2 n)

theorem core_arithmetic_mem_lem_830 (hW : Over k W) (m : p.Monic) (hp : W.valuation (aeval T p) < 1) : T ∈ W := by
  by_contra n
  have := invertibleOfNonzero (a := T) (by rintro rfl; exact n W.zero_mem)
  have e := eval₂_reverse_mul_pow (algebraMap k K) T p
  rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (Invertible.ne_zero T)),
    ← inv_pow, mul_comm] at e
  have z := artin_galois_eq_zero_of_mvpoly_poly_lem_94 (a := 0) (q := p.reverse) hW (by simpa using core_arithmetic_iff_lem_744 n)
    (e ▸ val_lt_lem_230 (pow_mem ((W.valuation_le_one_iff _).1 (core_arithmetic_iff_lem_744 n).le) _) hp)
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, m.leadingCoeff] at z
  exact one_ne_zero z

theorem deriv_eq_lem_812 (hq : aeval T q ≠ 0) (e : g * aeval T q = aeval T p) :
    D k K g = ((aeval T q)⁻¹ * (aeval T (derivative p) - g * aeval T (derivative q))) • D k K T := by
  have := congrArg (D k K) e
  rw [Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval] at this
  rw [mul_smul, sub_smul, mul_smul, ← this, add_sub_cancel_left, inv_smul_smul₀ hq]

theorem integral_le_of_convex_lem (hg : k⟮T⟯ = ⊤) (hW : Over k W) (h : T ∈ W) (m : g ∈ W) : ∃ d ∈ W, D k K g = d • D k K T := by
  obtain ⟨r, s, c, hs, e⟩ := matrix_linear_eq_lem_4940 hg g
  exact ⟨_, mul_mem (polynomial_rings_mem_of_coprime_lem hW h c e m) (sub_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hW h _) (mul_mem m (artin_galois_mem_of_mvpoly_poly_lem_90 hW h _))), deriv_eq_lem_812 hs e⟩

theorem schemes_curves_eq_lem_836 (m : ℕ) (d : K) (ω : Ω[K⁄k]) : power_2 k m (d • ω) = d ^ m • power_2 k m ω := by
  rw [← Fin.prod_const]
  exact (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => d) fun _ => ω

theorem abelian_heights_exists_of_prime_spectrum_lem_2 (hg : k⟮T⟯ = ⊤) (hW : Over k W) (h : T ∈ W) {m : ℕ} {ω} (hω : ω ∈ pluriformsOn k m (W : Set K)) :
    ∃ c ∈ W, ω = c • power_2 k m (D k K T) := by
  induction hω using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    choose d hd e using fun i => integral_le_of_convex_lem hg hW h (hu i)
    exact ⟨c * ∏ i, d i, mul_mem hc (prod_mem fun i _ => hd i), by
      simp only [e, mul_smul]; exact congrArg _ ((PiTensorProduct.tprod K).map_smul_univ d _)⟩
  | zero => exact ⟨0, zero_mem _, (zero_smul _ _).symm⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, hc, rfl⟩ := a
    obtain ⟨d, hd, rfl⟩ := b
    exact ⟨c + d, add_mem hc hd, (add_smul _ _ _).symm⟩
  | smul a _ _ b =>
    obtain ⟨d, hd, rfl⟩ := b
    exact ⟨algebraMap k K a * d, mul_mem (hW a) hd, by rw [mul_smul, algebraMap_smul]⟩

theorem abs_exists_of_irred_lem (hq : q ≠ 0) (h : ∀ r, Irreducible r → r ∣ q → r ∣ p) : ∃ N, q ∣ p ^ N := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu => exact ⟨0, hu.dvd⟩
  | mul a i ha hi ih =>
    obtain ⟨N, hN⟩ := ih ha fun r hr d => h r hr (d.mul_left _)
    exact ⟨N + 1, pow_succ' p N ▸ mul_dvd_mul (h i hi (dvd_mul_right _ _)) hN⟩

theorem fin_place_eq_of_prime_spectrum_lem (hT : Transcendental k T) (hg : k⟮T⟯ = ⊤)
    (h : ∀ W : ValuationSubring K, Over k W → T ∈ W → g ∈ W ∨ W.valuation (aeval T q) < 1) :
    ∃ (p : k[X]) (N : ℕ), g * aeval T (q ^ N) = aeval T p := by
  obtain ⟨r, s, c, hs, e⟩ := matrix_linear_eq_lem_4940 hg g
  obtain ⟨N, d, hd⟩ := abs_exists_of_irred_lem (q := s) (p := q) (by rintro rfl; simp at hs) fun i hi ⟨d, hd⟩ => by
    obtain ⟨W, hW, m, l⟩ := polynomial_rings_eq_lem_5426 hT hi.not_isUnit
    refine (h W hW m).elim (fun coreArithmeticDef_2634 => ((coprime_val_iff_lem hs).1 (polynomial_rings_mem_of_coprime_lem hW m c e coreArithmeticDef_2634) ?_).elim) (polynomial_rings_dvd_of_irred_val_lem hW m hi l)
    rw [hd, mul_comm, map_mul]
    exact val_lt_lem_230 (artin_galois_mem_of_mvpoly_poly_lem_90 hW m d) l
  exact ⟨r * d, N, by rw [hd, map_mul, map_mul, ← mul_assoc, e]⟩

end Arithmetic2.SmoothCurve.SchemesCurvesNs12.CoreArithmeticNs12
