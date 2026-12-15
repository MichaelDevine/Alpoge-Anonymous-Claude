import Proofs.ArtinGalois.MatrixLinearNs706ArtinGaloisLe

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
namespace MatrixLinearNs706
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m k : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L}
  {Δ : SchemesCurvesNs262 K L m} {W : ValuationSubring K}

theorem matrix_linear_le_lem_1834 {R : Subring K} (g : Δ.CoreArithmeticNs3170 R Q d k) (b : Bool) : Δ.ring R b ≤ tendsto_eq_lem_112 R (Δ.φ b) :=
  ideal_eventually_lem.2 ⟨fun _ => core_arithmetic_mem_lem_386, by rintro _ ⟨i, rfl⟩; exact g.integral b i⟩

theorem matrix_linear_mem_lem_1640 {R : Subring K} (g : Δ.CoreArithmeticNs3170 R Q d k) {b : Bool} {c : ComplexAnalyticNs64 K L m} (hc : c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b) :
    c.val c.h ∈ Δ.ring R b := by
  obtain ⟨e, cg, hz, -⟩ := g.artin_galois_eq_lem_7100 b c hc
  exact artin_galois_mem_lem_720 (fun _ => core_arithmetic_iff_lem_466) (e ▸ (g.mem b).2) hz fun i j => (cg.coeff i j).2

theorem convex_measure_exists_lem_112 (g : Δ.CoreArithmeticNs3170 W.toSubring Q d k) {U : ValuationSubring L} (hU : WittSubspaceWeightNs2 W U) {b : Bool}
    (hb : Δ.φ b ∈ U) : ∃ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, ∀ x ∈ c.ring W.toSubring, x ∈ U := by
  have le : ∀ x ∈ Δ.ring W.toSubring b, x ∈ U := fun x hx => artin_galois_le_lem_1992 hU hb (matrix_linear_le_lem_1834 g b hx)
  obtain ⟨β, hβ, e⟩ := g.cover b
  have : ∃ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, 1 ≤ U.valuation (c.val c.h) := by
    by_contra! c
    have := U.valuation.map_sum_lt one_ne_zero (s := Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b) (f := fun c => β c * c.val c.h) fun i hi => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (le _ (hβ i)))).trans_lt (c i hi)
    simp [e] at this
  obtain ⟨c, hc, h⟩ := this
  obtain ⟨e, -, hz, -⟩ := g.artin_galois_eq_lem_7100 b c hc
  refine ⟨c, hc, fun x hx => (ideal_eventually_lem (C := U.toSubring)).2 ⟨fun a ha => (hU a).2 ha, ?_⟩ hx⟩
  rintro _ (rfl | rfl | rfl)
  · exact e ▸ hb
  · exact le _ hz
  · exact (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

theorem log_mem_lem {c : ComplexAnalyticNs64 K L m} (g : c.CoreArithmeticNs3170 W.toSubring Q) (h0 : c.val (derivative c.G) ≠ 0)
    {U : ValuationSubring L} (le : ∀ x ∈ c.ring W.toSubring, x ∈ U) {t : L} (ht : ∀ v, d v / v / t ∈ U) :
    c.log_eq_lem_2 Q d / t ∈ U := by
  have hφ : c.φ ∈ c.ring W.toSubring := witt_subspace_mem_lem_370 (by simp)
  have hz : c.z ∈ c.ring W.toSubring := witt_subspace_mem_lem_370 (by simp)
  have key : ∀ v, d v / t = d v / v / t * v := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · field_simp
  have ht' : ∀ v ∈ U, d v / t ∈ U := fun v core_arithmetic_eq_lem_15176 => key v ▸ mul_mem (ht v) core_arithmetic_eq_lem_15176
  rcases hm : c.core_arithmetic_eq_lem_14220 with _ | j
  · have e : c.log_eq_lem_2 Q d = d c.φ / c.val (derivative c.G) := by simp [ComplexAnalyticNs64.log_eq_lem_2, ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, hm]
    have r := log_card_sum_le_lem d c.φ c.z c.G
    change d (c.val _) = c.val _ * _ + c.val _ * _ at r
    rw [g.root, map_zero] at r
    have G := fun i j => (g.coeff i j).1
    have v : ∀ p : K[X][Y], (∀ i j, (p.coeff i).coeff j ∈ W.toSubring) → c.val p ∈ U := fun p hp =>
      le _ (artin_galois_mem_lem_720 (fun _ => core_arithmetic_iff_lem_466) hφ hz hp)
    rw [e]
    obtain ⟨p, rfl | rfl | rfl, p0, -, hp⟩ := g.nodal
    · have : d c.φ / c.val (derivative c.G) = -(c.val (mvpoly_poly_tot_deg_le_lem c.G))⁻¹ * d c.z := by
        field_simp
        linear_combination -r
      rw [this, mul_div_assoc]
      exact mul_mem (neg_mem (le _ hp)) (ht' _ (le _ hz))
    · rw [div_right_comm, div_eq_mul_inv]
      exact mul_mem (ht' _ (le _ hφ)) (le _ hp)
    · have H : c.val (deriv_sum_eq_of_diff_lem_2 c.G) = c.val (mvpoly_poly_tot_deg_le_lem (mvpoly_poly_tot_deg_le_lem c.G)) * c.val (derivative (derivative c.G)) -
          c.val (mvpoly_poly_tot_deg_le_lem (derivative c.G)) ^ 2 := by simp only [ComplexAnalyticNs64.val, deriv_sum_eq_of_diff_lem_2, map_sub, map_mul, map_pow]
      have r1 := log_card_sum_le_lem d c.φ c.z (mvpoly_poly_tot_deg_le_lem c.G)
      have r2 := log_card_sum_le_lem d c.φ c.z (derivative c.G)
      rw [deriv_coeff_eq_lem_50] at r1
      change d (c.val _) = c.val _ * _ + c.val _ * _ at r1 r2
      have mvpoly_poly_tot_deg_le_lem_236 : d c.z = -(c.val (mvpoly_poly_tot_deg_le_lem c.G) * d c.φ) / c.val (derivative c.G) := by
        field_simp
        linear_combination -r
      refine artin_galois_mem_lem_1074 U (A := c.val (mvpoly_poly_tot_deg_le_lem c.G)) (v _ (deriv_coeff_mem_lem (deriv_coeff_mem_lem G))) (v _ (deriv_coeff_mem_lem (deriv_mem_lem_50 G)))
        (v _ (deriv_mem_lem_50 (deriv_mem_lem_50 G))) (ht (c.val (mvpoly_poly_tot_deg_le_lem c.G))) (ht (c.val (derivative c.G))) (H ▸ p0) (H ▸ le _ hp) h0 ?_ ?_
      · rw [← key, r1, mvpoly_poly_tot_deg_le_lem_236, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
      · rw [← key, r2, mvpoly_poly_tot_deg_le_lem_236, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
  · have e : d (c.coeff_tot_deg_le_of_abs_lem Q) = d c.φ := by simp [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, hm]
    have : c.log_eq_lem_2 Q d / t = (c.val (derivative c.G))⁻¹ * (d (c.coeff_tot_deg_le_of_abs_lem Q) / c.coeff_tot_deg_le_of_abs_lem Q / t) := by
      rw [ComplexAnalyticNs64.log_eq_lem_2, e]; ring
    exact this ▸ mul_mem (le _ (g.point     j hm).1.2.2) (ht _)

theorem abs_mem_lem_180 {R : Subring K} {c : ComplexAnalyticNs64 K L m} (g : c.CoreArithmeticNs3170 R Q) : c.coeff_tot_deg_le_of_abs_lem Q ∈ c.ring R := by
  rcases hm : c.core_arithmetic_eq_lem_14220 with _ | j
  · simp [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, hm]
  · simp only [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, hm, Option.elim]
    exact sub_mem (witt_subspace_mem_lem_370 (by simp)) (core_arithmetic_iff_lem_466 ((g.point j hm).2.1 _ (by simp)).2)

theorem coeff_mem_lem_74 {R : Subring K} (g : Δ.CoreArithmeticNs3170 R Q d k) (b : Bool) : Transcendental K (Δ.φ b) := by
  cases b
  · exact g.tr
  · exact fun c => g.tr (IsAlgebraic.inv_iff.1 c)

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L]

theorem matrix_linear_dvd_of_ideal_prime_lem (h : CoreArithmeticStruct164) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hφ : Transcendental K φ) {D p : K[X]} {i : ℕ}
    (hi : IsMatrixLinearNeZeroPred60 W.toSubring (D.coeff i)) (hp : ∀ n, (D * p).coeff n ∈ W) (n : ℕ) : p.coeff n ∈ W := by
  obtain ⟨V, hV⟩ := (h.closure K L W hW φ hφ).2.1
  obtain ⟨-, h1, -, h2⟩ := (h.basic K L W hW).2.2.1 V
  have h3 := (h2 φ hV).2
  obtain ⟨a, ha⟩ := h1 (aeval φ D)
  have CoreArithmeticNs646 : aeval φ D ≠ 0 := fun e => hi.1 (by
    rw [transcendental_iff_injective.1 hφ (e.trans (map_zero _).symm), coeff_zero])
  have a0 : algebraMap K L a ≠ 0 := fun e => CoreArithmeticNs646 (by simpa [e] using ha)
  have v0 := (map_ne_zero V.V.valuation).2 a0
  have h4 := (h3 (C a⁻¹ * D)).1 (by
    rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀ v0]) i
  have h5 : a⁻¹ ∈ W := by
    have := mul_mem h4 (show _ ∈ W from hi.2.2)
    rwa [coeff_C_mul, mul_inv_cancel_right₀ hi.1] at this
  have core_arithmetic_eq_lem_23628 : (aeval φ D)⁻¹ ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_inv₀, ha, ← map_inv₀, ← map_inv₀, V.V.valuation_le_one_iff]
    exact (V.above _).2 h5
  have := mul_mem core_arithmetic_eq_lem_23628 ((h3 _).2 hp)
  rw [map_mul, inv_mul_cancel_left₀ CoreArithmeticNs646] at this
  exact (h3 _).1 this n

theorem matrix_linear_eq_lem_7284 (h : CoreArithmeticStruct164) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : Δ.CoreArithmeticNs3170 W.toSubring Q d k) (b : Bool) :
    Δ.ring W.toSubring b = tendsto_eq_lem_112 W.toSubring (Δ.φ b) := by
  have le := matrix_linear_le_lem_1834 g b
  refine le_antisymm le fun y hy => ?_
  have tr := coeff_mem_lem_74 g b
  have := separable_exists_lem_6 tr
  have T := (h.closure K L W hW _ tr).2.2.2.2.2.1
  have T' : ∀ x ∈ tendsto_eq_lem_112 W.toSubring (Δ.φ b), (Algebra.trace K⟮Δ.φ b⟯ L x : L) ∈ Δ.ring W.toSubring b := fun x hx => by
    obtain ⟨p, hp, hp'⟩ := T x hx
    rw [hp]
    exact artin_galois_mem_of_mvpoly_poly_lem_90 (R := W.toSubring) (fun _ => core_arithmetic_iff_lem_466) (g.mem b).2 hp'
  obtain ⟨β, p, i, hβ, hp, hi⟩ := g.discr b
  have hD := discr_mem_lem tr _ β p hβ hp (fun e => hi.1 (by rw [e, coeff_zero]))
    (fun a a' => by rw [← hp a a']; exact T' _ (le (mul_mem (hβ a) (hβ a')))) y fun a => T' _ (mul_mem hy (le (hβ a)))
  obtain ⟨a, -, a0, ha⟩ := mvpoly_poly_exists_lem_294 W (g.normal b (val_exists_lem_14 le_top hy))
  obtain ⟨γ, hγ, e⟩ := g.cover b
  refine artin_galois_mem_of_sum_lem_8 _ _ γ (fun c => c.val c.h) hγ (fun c => matrix_linear_mem_lem_1640 g) e fun c hc => ?_
  obtain ⟨h_step_hyp_38766, cg, hz, he, -⟩ := g.artin_galois_eq_lem_7100 b c hc
  obtain ⟨f1, -, f2, linear_recurrence_eq_lem_228, -⟩ := h.absDef_38 K L m Q _ c cg
  have le' : Δ.ring W.toSubring b ≤ c.ring W.toSubring :=
    ideal_eventually_lem.2 ⟨fun _ => core_arithmetic_iff_lem_466, by rintro _ ⟨i, rfl⟩; exact he i⟩
  have hh : c.val c.h ∈ gen W.toSubring {c.φ, c.z} :=
    artin_galois_mem_lem_720 (fun _ => core_arithmetic_iff_lem_466) (witt_subspace_mem_lem_370 (by simp)) (witt_subspace_mem_lem_370 (by simp)) fun i j => (cg.coeff i j).2
  obtain ⟨n, hn⟩ := (linear_recurrence_eq_lem_228 _).1 (le' hD)
  obtain ⟨n', hn'⟩ := (linear_recurrence_eq_lem_228 _).1 (le' ha)
  obtain ⟨q, dq, hq, eq⟩ := (f2 _).1 (mul_mem (pow_mem hh n') hn)
  obtain ⟨q', h_step_hyp_26184, -, eq'⟩ := (f2 _).1 (mul_mem (pow_mem hh n) hn')
  have h_ne_zero_hyp_606 := (_root_.map_ne_zero (algebraMap K L)).2 a0
  have e1 : c.val (C (C a⁻¹) * q') = c.val c.h ^ (n + n') * y := by
    rw [ComplexAnalyticNs64.val, map_mul, aevalAeval_C, aeval_C, ← ComplexAnalyticNs64.val, eq', map_inv₀]
    field_simp
    ring
  have e2 : C p.det * (C (C a⁻¹) * q') - q = 0 := by
    refine eq_zero_of_dvd_of_degree_lt ((f1 _).1 ?_) ((degree_sub_le _ _).trans_lt (max_lt ?_ dq))
    · rw [ComplexAnalyticNs64.val, map_sub, map_mul, aevalAeval_C, ← ComplexAnalyticNs64.val, ← ComplexAnalyticNs64.val, e1, eq, h_step_hyp_38766]; ring
    · rw [← mul_assoc, ← C_mul, ← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt h_step_hyp_26184
  refine ⟨n + n', e1 ▸ artin_galois_mem_lem_720 (R := W.toSubring) (fun _ => core_arithmetic_iff_lem_466) (h_step_hyp_38766 ▸ (g.mem b).2) hz fun j => ?_⟩
  refine matrix_linear_dvd_of_ideal_prime_lem h hW tr hi fun l => ?_
  rw [← coeff_C_mul, sub_eq_zero.1 e2]
  exact hq j l

theorem coeff_mem_of_inj_lem (h : CoreArithmeticStruct164) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.CoreArithmeticNs3170 W.toSubring Q d k)
    (V : Comp2 L W) {x : L} (hx : ConvexMeasureNs1152 K V.V x) (i : Fin Δ.n) : Δ.e i / d x ^ k ∈ V.V := by
  obtain ⟨b, hb⟩ : ∃ b, Δ.φ b ∈ V.V := (V.V.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨c, hc, le⟩ := convex_measure_exists_lem_112 g V.above hb
  obtain ⟨-, cg, -, he, u0, hu, -⟩ := g.artin_galois_eq_lem_7100 b c hc
  have := log_mem_lem cg (h.absDef_38 K L m Q _ c cg).2.1 le (h.derive K L W hW d hd V x hx).2.1
  have := mul_mem (mul_mem (le _ (he i)) (le _ hu)) (pow_mem this k)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ core_arithmetic_eq_lem_20322] at this

theorem matrix_linear_mem_of_sum_lem (h : CoreArithmeticStruct164) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.CoreArithmeticNs3170 W.toSubring Q d k)
    (a : Fin Δ.n → K) (ha : ∀ V ∈ tot_deg_sum_prod_exists_lem W Δ.f, (∑ i, a i • Δ.e i) / d Δ.f ^ k ∈ V.V) (i : Fin Δ.n) : a i ∈ W := by
  obtain ⟨-, -, -, -, c1, T, -⟩ := h.closure K L W hW _ g.tr
  have e : (∑ i, a i • Δ.e i) / Δ.η = ∑ i, algebraMap K L (a i) * (Δ.e i / Δ.η) := by
    simp only [Finset.sum_div, Algebra.smul_def, mul_div_assoc]
  have hy : (∑ i, a i • Δ.e i) / Δ.η ∈ tendsto_eq_lem_112 W.toSubring Δ.f := by
    refine (c1 _).2 ⟨e ▸ sum_mem fun i _ => mul_mem (core_arithmetic_mem_lem_386 trivial) (val_exists_lem_14 le_top (g.integral false i)),
      fun V hV => ?_⟩
    obtain ⟨c, hc, le⟩ := convex_measure_exists_lem_112 g V.above (b := false) hV.1
    obtain ⟨h_step_hyp_38766, cg, -, -, u0, -, hu⟩ := g.artin_galois_eq_lem_7100 _ c hc
    have d0 := (h.derive K L W hW d hd V _ hV).1
    have : d Δ.f / c.log_eq_lem_2 Q d ∈ V.V := by
      rw [ComplexAnalyticNs64.log_eq_lem_2, show c.φ = Δ.f from h_step_hyp_38766, div_div_cancel₀ d0]
      exact le _ (mul_mem (artin_galois_mem_lem_720 (fun _ => core_arithmetic_iff_lem_466) (witt_subspace_mem_lem_370 (by simp)) (witt_subspace_mem_lem_370 (by simp))
        (deriv_mem_lem_50 fun i j => (cg.coeff i j).1)) (abs_mem_lem_180 cg))
    have := mul_mem (mul_mem (ha V hV) (pow_mem this k)) (le _ hu)
    rwa [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero k d0), div_mul_div_cancel₀ (div_ne_zero_iff.1 u0).2] at this
  obtain ⟨γ, p, j, hγ, hp, u0, -, hu⟩ := g.dual
  have hγ' := fun a => matrix_linear_le_lem_1834 g false (hγ a)
  have T' : ∀ x ∈ tendsto_eq_lem_112 W.toSubring Δ.f, ∀ p, IsMatrixLinearEqPred782 Δ.f x p → ∀ n, p.coeff n ∈ W := fun x hx p hp => by
    obtain ⟨q, hq, hq'⟩ := T x hx
    exact artin_galois_eq_lem_8588 g.tr hq hp ▸ hq'
  have := det_mem_of_matrix_lem_32 W.toSubring (Matrix.of fun a a' => (p a a').coeff (j a')).transpose a
    (fun l l' => T' _ (mul_mem (g.integral false l') (hγ' l)) _ (hp l' l) _) (fun l => by
      have := T' _ (mul_mem hy (hγ' l)) (∑ i, a i • p i l) (by
        rw [IsMatrixLinearEqPred782, e, Finset.sum_mul, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower, map_smul, ← hp i l]
        rfl) (j l)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this) i
  rw [Matrix.det_transpose] at this
  have := mul_mem hu (by convert this : (Matrix.of fun a a' => (p a a').coeff (j a')).det * a i ∈ W.toSubring)
  rwa [inv_mul_cancel_left₀ u0] at this

end MatrixLinearNs706
open MatrixLinearNs706

theorem submodule_eq_lem_106 (h : CoreArithmeticStruct164) : AbelianHeightsNs4 := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ hd g
  refine ⟨matrix_linear_eq_lem_7284 h hW g, fun y => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun V x hx => ?_⟩
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem ((V.above _).2 (ha i)) (coeff_mem_of_inj_lem h hW hd g V hx i)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    exact ⟨a, matrix_linear_mem_of_sum_lem h hW hd g a fun V hV => h2 V _ hV, rfl⟩

end Arithmetic2.CoreArithmeticNs50
