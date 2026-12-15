import Proofs.WittSubspace.OneWittSubspaceNs76
import Proofs.CoreArithmetic.Data2LogAbsEq
import Proofs.CoreArithmetic.Data2ExpLt4

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.Flat.One
open NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs308

variable {F : Type} [Field F] [NumberField F]

private theorem inf_place_le_lem_24 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem inf_place_log_le_lem {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem exp_le_of_inf_place_lem_2 {x : 𝓞 F} {c : ℝ} (h : logHeightFinrankDef_2 x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold logHeightFinrankDef_2 at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (inf_place_le_lem_24 v _).trans ((le_max_right _ _).trans h)

omit [NumberField F] in
private theorem inf_place_log_ne_zero_lem {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

private theorem witt_subspace_le_of_inf_place_log_lem {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : logHeightFinrankDef_2 x ≤ c := by
  unfold logHeightFinrankDef_2
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc)
    (inf_place_log_le_lem fun v => (Real.log_le_iff_le_exp (inf_place_log_ne_zero_lem hx v)).1 (h v))

private theorem log_le_of_exp_lem_28 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

omit [NumberField F] in
private theorem log_eq_of_inf_place_lem_4 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (inf_place_log_ne_zero_lem hx v).ne' (inf_place_log_ne_zero_lem hy v).ne']

omit [NumberField F] in
private theorem log_eq_of_inf_place_lem_6 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem inf_place_log_prop_of_sum_lem {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (inf_place_log_ne_zero_lem hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

private theorem inf_place_le_of_finrank_lem (hB : InfPlaceIdealNormIdealStruct18) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * finrankExpDef_4 F) + logNorm c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < finrankExpDef_4 F := by linarith [(Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1]
  have h3μ : (0 : ℝ) < 3 * finrankExpDef_4 F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExpDef_4 F) with h_step_hyp_57466
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_step_hyp_6248 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * logNorm c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.CoreArithmeticNs1100.finrank_log_abs_eq_lem c hc, Real.exp_log hpos]
  have mvpoly_poly_tot_deg_le_lem_206 : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExpDef_4 F) := by
      simp only [h_step_hyp_57466, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact mvpoly_poly_tot_deg_le_lem_206)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have core_arithmetic_eq_lem_15176 := hw v
    have e1 : finrankExpDef_4 F * N v = T v / 3 := by simp only [h_step_hyp_57466]; field_simp
    have e2 : 3 * finrankExpDef_4 F * N v = T v := by simp only [h_step_hyp_57466]; field_simp
    exact ⟨e1 ▸ core_arithmetic_eq_lem_15176.1, e2 ▸ core_arithmetic_eq_lem_15176.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem log_le_lem_46 : Real.log 3 ≤ 4 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end WittSubspaceNs308

open WittSubspaceNs308 in
theorem witt_subspace_eq_lem_3008 : IsWittSubspaceEqPred1126 := by
  intro hB F _ _ x Δ θ a b r j hr hθ hb
  obtain ⟨⟨-, h_ne_zero_hyp_608⟩, ⟨-, -, hΔ, h_step_hyp_156⟩, ⟨-, hll⟩, -⟩ := hb
  have hl : poly_eq_lem_2 j a b ≠ 0 := h_ne_zero_hyp_608 j
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ : 2 ≤ finrankExpDef_4 F := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1
  have h_log_le_hyp_310 : 0 ≤ Real.log (3 * finrankExpDef_4 F) := Real.log_nonneg (by linarith)
  have h_le_hyp_6980 : 0 ≤ logHeightFinrankDef_2 Δ := Real.log_nonneg (le_max_left _ _)
  have h_ne_zero_hyp_2022 : 0 ≤ θ := by linarith
  have hL : ∀ v : InfinitePlace F, Real.log (v ((poly_eq_lem_2 j a b : 𝓞 F) : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (inf_place_log_ne_zero_lem hl v)).2 (exp_le_of_inf_place_lem_2 (hll j) v)
  have h_eq_hyp_1612 := inf_place_log_prop_of_sum_lem hl
  have h_step_hyp_6248 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_eq_hyp_2552 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F Δ Δ hΔ hΔ
  have h_log_le_hyp_540 : Real.log 3 ≤ 4 / 3 := log_le_lem_46
  have h_log_le_hyp_236 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set s : InfinitePlace F → ℝ := fun v => (((r : ℝ) - 1) * θ + Real.log (v ((poly_eq_lem_2 j a b : 𝓞 F) : F))) / r
    with hs
  have hrs : ∀ v : InfinitePlace F, (r : ℝ) * s v = ((r : ℝ) - 1) * θ + Real.log (v ((poly_eq_lem_2 j a b : 𝓞 F) : F)) := fun v => by
    simp only [hs]; field_simp
  have h_le_hyp_11650 : ∀ v : InfinitePlace F, s v ≤ θ := fun v => by
    have := hrs v; have := hL v; nlinarith
  obtain ⟨Y, h_dvd_hyp_92, h_mem_hyp_2608, h_le_hyp_1480⟩ := inf_place_le_of_finrank_lem hB hΔ (fun v => Real.exp (s v)) (fun v => Real.exp_pos _) (by
    simp only [Real.log_exp]
    have e : ∀ v : InfinitePlace F, (v.mult : ℝ) * s v =
        ((v.mult : ℝ) * (((r : ℝ) - 1) * θ) + (v.mult : ℝ) * Real.log (v ((poly_eq_lem_2 j a b : 𝓞 F) : F))) / r :=
      fun v => by simp only [hs]; ring
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, h_step_hyp_6248,
      le_div_iff₀ (by linarith)]
    have hX : Real.log (3 * finrankExpDef_4 F) + logNorm Δ ≤ θ / 32 := by linarith [h_eq_hyp_2552.2.1]
    have h1 : (Real.log (3 * finrankExpDef_4 F) + logNorm Δ) * r ≤ ((r : ℝ) - 1) * θ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg h_ne_zero_hyp_2022 (by linarith : (0 : ℝ) ≤ 31 * r / 32 - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le])
  have h_step_hyp_51112 : ∀ v : InfinitePlace F, s v - Real.log 3 ≤ Real.log (v (Y : F)) ∧ Real.log (v (Y : F)) ≤ s v :=
    fun v => log_le_of_exp_lem_28 (inf_place_log_ne_zero_lem h_mem_hyp_2608 v) (h_le_hyp_1480 v)
  have h_le_hyp_14374 : logHeightFinrankDef_2 Y ≤ θ := witt_subspace_le_of_inf_place_log_lem h_mem_hyp_2608 h_ne_zero_hyp_2022 fun v => (h_step_hyp_51112 v).2.trans (h_le_hyp_11650 v)
  have hc0 : Δ * Y ^ r ≠ 0 := mul_ne_zero hΔ (pow_ne_zero _ h_mem_hyp_2608)
  have h_ideal_eq_hyp_24 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F Δ (Y ^ r) hΔ (pow_ne_zero _ h_mem_hyp_2608)
  have h_eq_hyp_9722 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F Y Y h_mem_hyp_2608 h_mem_hyp_2608
  obtain ⟨n, core_arithmetic_mem_lem_832, core_arithmetic_le_lem_1142, hnb⟩ := inf_place_le_of_finrank_lem hB hc0
    (fun _ => Real.exp (((r : ℝ) + 1) * θ - r * Real.log 3)) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp, ← Finset.sum_mul, h_step_hyp_6248]
      rw [h_ideal_eq_hyp_24.2.2.1, h_eq_hyp_9722.2.2.2.1 r]
      have h2 : (r : ℝ) * Real.log 3 ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (r : ℝ) * logNorm Y ≤ r * θ := mul_le_mul_of_nonneg_left (h_eq_hyp_9722.2.1.trans h_le_hyp_14374) (by linarith)
      have core_arithmetic_prop_lem_2620 : Real.log (3 * finrankExpDef_4 F) + (logNorm Δ + r * logNorm Y) ≤
          ((r : ℝ) + 1) * θ - r * Real.log 3 := by linarith [h_eq_hyp_2552.2.1]
      exact mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 hd.le)
  have h_step_hyp_63368 : ∀ v : InfinitePlace F, ((r : ℝ) + 1) * θ - r * Real.log 3 - Real.log 3 ≤ Real.log (v (n : F)) ∧
      Real.log (v (n : F)) ≤ ((r : ℝ) + 1) * θ - r * Real.log 3 :=
    fun v => log_le_of_exp_lem_28 (inf_place_log_ne_zero_lem core_arithmetic_le_lem_1142 v) (hnb v)
  obtain ⟨ε, rfl⟩ := core_arithmetic_mem_lem_832
  have hε0 : ε ≠ 0 := right_ne_zero_of_mul core_arithmetic_le_lem_1142
  set E : 𝓞 F := Δ * ε * poly_eq_lem_2 j a b with hE
  have h_step_hyp_4904 : E ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hε0) hl
  have hrel : Δ * Y ^ r * ε * poly_eq_lem_2 j a b = Y ^ r * E := by rw [hE]; ring
  have h_step_hyp_47302 : ∀ v : InfinitePlace F, Real.log (v (E : F)) ≤ 2 * θ := by
    intro v
    have h := congrArg (fun z : 𝓞 F => Real.log (v (z : F))) hrel
    rw [log_eq_of_inf_place_lem_4 v core_arithmetic_le_lem_1142 hl, log_eq_of_inf_place_lem_4 v (pow_ne_zero _ h_mem_hyp_2608) h_step_hyp_4904, log_eq_of_inf_place_lem_6] at h
    have h4 := mul_le_mul_of_nonneg_left (h_step_hyp_51112 v).1 (by linarith : (0 : ℝ) ≤ r)
    have := hrs v
    have := (h_step_hyp_63368 v).2
    linarith
  have hw : WittSubspaceNs76.mvpolyPolyIdealDef ((j, none) : WittSubspaceNs76 r) = ![1, 2, r + 1] := rfl
  have he : WittSubspaceNs76.e ((j, none) : WittSubspaceNs76 r) = r := rfl
  refine ⟨![Y, E, Δ * Y ^ r * ε], ⟨fun i => ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [hw]
    fin_cases i
    · exact ⟨h_mem_hyp_2608, h_dvd_hyp_92, by simpa using h_le_hyp_14374⟩
    · exact ⟨h_step_hyp_4904, (show Δ ∣ E from ⟨ε * poly_eq_lem_2 j a b, by rw [hE]; ring⟩), by simpa using witt_subspace_le_of_inf_place_log_lem h_step_hyp_4904 (by linarith) h_step_hyp_47302⟩
    · refine ⟨core_arithmetic_le_lem_1142, (show Δ ∣ Δ * Y ^ r * ε from ⟨Y ^ r * ε, by ring⟩), ?_⟩
      have := witt_subspace_le_of_inf_place_log_lem core_arithmetic_le_lem_1142 (by nlinarith : 0 ≤ ((r : ℝ) + 1) * θ) fun v =>
        (h_step_hyp_63368 v).2.trans (by nlinarith)
      simpa using this
  · show Δ * Y ^ r * ε * poly_eq_lem_2 j a b = Y ^ (WittSubspaceNs76.e ((j, none) : WittSubspaceNs76 r)) * E
    rw [he, hrel]
  · show (r : ℝ) * Real.log (v (Y : F)) ≤ _
    have := mul_le_mul_of_nonneg_left (h_step_hyp_51112 v).2 (by linarith : (0 : ℝ) ≤ r)
    linarith [hrs v]
  · show _ ≤ Real.log (v ((Δ * Y ^ r * ε : 𝓞 F) : F))
    have := (h_step_hyp_63368 v).1
    nlinarith [mul_le_mul_of_nonneg_left h_log_le_hyp_540 (by linarith : (0 : ℝ) ≤ r + 1)]

end Arithmetic2.Flat.One
