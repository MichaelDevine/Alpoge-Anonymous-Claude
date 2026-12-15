import Proofs.WittSubspace.RelativeFormDefsOrderPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.AllDegreesForm

namespace WittSubspaceNs342

variable {F : Type} [Field F] [NumberField F]

theorem ideal_val_iff_of_fin_place_lem_12 (P : FinitePlace F) (x y : F) :
    P x ≤ P y ↔ P.maximalIdeal.valuation F x ≤ P.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq P x, ← FinitePlace.norm_embedding_eq P y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P.maximalIdeal)).le_iff_le

theorem ideal_val_iff_of_fin_place_lem_18 (P : FinitePlace F) (x y : F) :
    P x < P y ↔ P.maximalIdeal.valuation F x < P.maximalIdeal.valuation F y := by
  simpa only [not_le] using (ideal_val_iff_of_fin_place_lem_12 P y x).not

theorem val_eq_lem_60 (P : FinitePlace F) {x : F} {n : ℤ} (hx : x ≠ 0) (h : order P x = n) :
    P.maximalIdeal.valuation F x = WithZero.exp (-n) := by
  have core_arithmetic_eq_lem_15176 : P.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [← WithZero.exp_log core_arithmetic_eq_lem_15176, ← h, order, neg_neg]

theorem fin_place_eq_zero_lem (P : FinitePlace F) : order P (0 : F) = 0 := by
  simp [order]

variable {k : Type} [Field k] [NumberField k] [Algebra k F]

theorem witt_subspace_ne_zero_of_fin_place_lem_4 {w : FinitePlace k} {π : k} (hπ : order w π = 1) : w π < 1 := by
  have h0 : π ≠ 0 := by rintro rfl; simp [fin_place_eq_zero_lem] at hπ
  rw [← map_one w, ideal_val_iff_of_fin_place_lem_18, val_eq_lem_60 w h0 hπ, map_one, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num

theorem witt_subspace_le_of_fin_place_lem_26 {w : FinitePlace k} {π : k} (hπ : order w π = 1) (n : ℤ)
    (hn : w (n : k) < 1) : w (n : k) ≤ w π := by
  have h0 : π ≠ 0 := by rintro rfl; simp [fin_place_eq_zero_lem] at hπ
  have hcast : ((n : 𝓞 k) : k) = (n : k) := by simp
  rw [ideal_val_iff_of_fin_place_lem_12, val_eq_lem_60 w h0 hπ, ← hcast,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hmem : (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), ← map_one
      (w.maximalIdeal.valuation k), ← ideal_val_iff_of_fin_place_lem_18, map_one]
    simpa using hn
  have := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd w.maximalIdeal
      (n : 𝓞 k) 1).mpr
    (by rw [pow_one]; exact Ideal.dvd_span_singleton.mpr hmem)
  simpa using this

theorem ideal_lt_of_fin_place_lem {P : FinitePlace F} {w : FinitePlace k} {π : k} {e : ℤ}
    (hP : LiesOver2 P w) (hπ : order w π = 1) (he : order P (algebraMap k F π) = e) :
    0 < e ∧ P.maximalIdeal.asIdeal ^ (e.toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  obtain ⟨m, hm, h_eq_hyp_998⟩ := hP
  have h0 : π ≠ 0 := by rintro rfl; simp [fin_place_eq_zero_lem] at hπ
  have h_deriv_hyp_28 : algebraMap k F π ≠ 0 := (map_ne_zero _).mpr h0
  have mvpolyPolyMatrixDef_154 := val_eq_lem_60 P h_deriv_hyp_28 he
  have hlt : P (algebraMap k F π) < 1 := by
    rw [h_eq_hyp_998]; exact pow_lt_one₀ (apply_nonneg w π) (witt_subspace_ne_zero_of_fin_place_lem_4 hπ) hm.ne'
  have h_lt_hyp_36 : 0 < e := by
    rw [← map_one P, ideal_val_iff_of_fin_place_lem_18, mvpolyPolyMatrixDef_154, map_one, ← WithZero.exp_zero,
      WithZero.exp_lt_exp] at hlt
    omega
  refine ⟨h_lt_hyp_36, ?_⟩
  have hmax : (P.maximalIdeal.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ _
  have hdvd : P.maximalIdeal.asIdeal ^ e.toNat ∣
      (P.maximalIdeal.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 F)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    intro n hn
    rw [Ideal.under, Ideal.mem_comap] at hn
    rw [Ideal.mem_comap]
    simp only [algebraMap_int_eq, eq_intCast] at hn ⊢
    have h_ne_zero_hyp_980 : P (n : F) < 1 := by
      have := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)
        P.maximalIdeal (n : 𝓞 F)).mpr hn
      rw [← map_one P, ideal_val_iff_of_fin_place_lem_18, map_one]
      simpa using this
    have h_step_hyp_11646 : P (n : F) = w (n : k) ^ m := by
      rw [← h_eq_hyp_998, map_intCast (algebraMap k F)]
    have hwn : w (n : k) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      exact absurd (h_step_hyp_11646 ▸ h_ne_zero_hyp_980) (not_lt.mpr (one_le_pow₀ hc))
    have hle : P (n : F) ≤ P (algebraMap k F π) := by
      rw [h_step_hyp_11646, h_eq_hyp_998]
      exact pow_le_pow_left₀ (apply_nonneg w _) (witt_subspace_le_of_fin_place_lem_26 hπ n hwn) m
    rw [ideal_val_iff_of_fin_place_lem_12, mvpolyPolyMatrixDef_154] at hle
    have hcast : ((n : 𝓞 F) : F) = (n : F) := by simp
    rw [← hcast, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hle' : P.maximalIdeal.intValuation (n : 𝓞 F) ≤ WithZero.exp (-(e.toNat : ℤ)) := by
      rwa [Int.toNat_of_nonneg h_lt_hyp_36.le]
    exact Ideal.dvd_span_singleton.mp
      ((IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd _ _ _).mp hle')
  exact pow_sub_one_dvd_differentIdeal ℤ P.maximalIdeal.asIdeal e.toNat
    (Ideal.under_ne_bot ℤ P.maximalIdeal.ne_bot) hdvd

theorem ideal_coprime_prop_of_fin_place_lem {P Q : FinitePlace F} (h : P ≠ Q) (a b : ℕ) :
    IsCoprime (P.maximalIdeal.asIdeal ^ a) (Q.maximalIdeal.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne P.maximalIdeal.isMaximal
    Q.maximalIdeal.isMaximal fun h' => h (FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext h')))).pow

theorem ideal_norm_ideal_le_of_prod_lem (s : Finset (FinitePlace F)) (a : FinitePlace F → ℕ)
    (hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ a P) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
      Real.log |(discr F : ℝ)| := by
  have hpos : ∀ P : FinitePlace F, 0 < Ideal.absNorm P.maximalIdeal.asIdeal := fun P =>
    Nat.pos_of_ne_zero fun h => P.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  calc ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
      = Real.log ((∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · exact Finset.sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
        · exact fun P _ => by exact_mod_cast (pow_pos (hpos P) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) :=
        Real.log_le_log (by exact_mod_cast Finset.prod_pos fun P _ => pow_pos (hpos P) _)
          (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

end WittSubspaceNs342

open WittSubspaceNs342 in
theorem ideal_lt_lem_6 : WittSubspaceNs342 := by
  intro k F _ _ _ _ _ s e h
  have key : ∀ P ∈ s,
      0 < e P ∧ P.maximalIdeal.asIdeal ^ ((e P).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro P hP
    obtain ⟨w, π, h_eq_hyp_998, hπ, he⟩ := h P hP
    exact ideal_lt_of_fin_place_lem h_eq_hyp_998 hπ he
  have hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ ((e P).toNat - 1)) ∣ differentIdeal ℤ (𝓞 F) :=
    Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ideal_coprime_prop_of_fin_place_lem hPQ _ _) fun P hP => (key P hP).2
  have hsum := ideal_norm_ideal_le_of_prod_lem s (fun P => (e P).toNat - 1) hdvd
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [discrFinrankLogDef_4, mul_div_cancel₀ _ hd]
  refine (Finset.sum_congr rfl fun P hP => ?_).trans_le hsum
  have h1 : 1 ≤ (e P).toNat := by have := (key P hP).1; omega
  rw [Nat.cast_sub h1, Nat.cast_one]
  congr 2
  exact_mod_cast (Int.toNat_of_nonneg (key P hP).1.le).symm

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Real Module Function
open AbcStatement (ht)

namespace WittSubspaceNs200

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_eq_lem_1940 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (min a b) = log a + log b - log (max a b) := by
  have h := congrArg log (min_mul_max a b)
  rw [log_mul (lt_min ha hb).ne' (lt_max_of_lt_left ha).ne', log_mul ha.ne' hb.ne'] at h
  linarith

omit [NumberField F] in
theorem witt_subspace_le_of_inf_place_lem_28 (w : InfinitePlace F) (y : F) :
    max 1 (w y) / 2 ≤ max (w y) (w (1 - y)) := by
  have h1 : w 1 ≤ w y + w (1 - y) := by
    have := w.1.add_le y (1 - y)
    rw [add_sub_cancel] at this
    exact this
  rw [map_one] at h1
  have hy := le_max_left (w y) (w (1 - y))
  have hy' := le_max_right (w y) (w (1 - y))
  rcases le_total 1 (w y) with h | h
  · rw [max_eq_right h]; linarith [(w.1.nonneg y : 0 ≤ w y)]
  · rw [max_eq_left h]; linarith

theorem witt_subspace_le_of_fin_place_lem_42 (P : FinitePlace F) (y : F) : max 1 (P y) ≤ max (P y) (P (1 - y)) := by
  have h := P.add_le y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact max_le h (le_max_left _ _)

theorem inf_place_log_eq_zero_of_fin_place_lem_4 {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F))
    (hS : mulSupport (fun P : FinitePlace F => P x) ⊆ S) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log (w x) + ∑ P ∈ S, log (P x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ hS] at h
  have hw : ∀ w : InfinitePlace F, w x ≠ 0 := fun w => (w.pos_iff.mpr hx).ne'
  have hP : ∀ P : FinitePlace F, P x ≠ 0 := fun P => (FinitePlace.pos_iff.mpr hx).ne'
  have h2 := congrArg log h
  rw [log_one, log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hw w))
    (Finset.prod_ne_zero_iff.mpr fun P _ => hP P), log_prod (fun w _ => pow_ne_zero _ (hw w)),
    log_prod (fun P _ => hP P)] at h2
  simpa only [log_pow] using h2

end WittSubspaceNs200

open WittSubspaceNs200 in
theorem witt_subspace_ne_zero_lem_284 : WittSubspaceNs200 := by
  intro F _ _ y hy hy1
  classical
  have h_step_hyp_28336 : (1 : F) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  set S : Finset (FinitePlace F) := (FinitePlace.hasFiniteMulSupport hy).toFinset ∪
    (FinitePlace.hasFiniteMulSupport h_step_hyp_28336).toFinset with h_step_hyp_43226
  have h_step_hyp_3070 : mulSupport (fun P : FinitePlace F => P y) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hS1 : mulSupport (fun P : FinitePlace F => P (1 - y)) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hout : ∀ P, P ∉ S → P y = 1 ∧ P (1 - y) = 1 := fun P hP =>
    ⟨not_not.mp fun h => hP (h_step_hyp_3070 h), not_not.mp fun h => hP (hS1 h)⟩
  have log_supp_eq_of_matrix_lem : ∑ᶠ P : FinitePlace F, log (min (P y) (P (1 - y))) =
      ∑ P ∈ S, log (min (P y) (P (1 - y))) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    obtain ⟨a, b⟩ := hout P h
    exact hP (by simp [a, b])
  have core_arithmetic_le_lem_2380 : ∑ᶠ P : FinitePlace F, log⁺ (P y) = ∑ P ∈ S, log⁺ (P y) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    exact hP (by simp [(hout P h).1])
  have hh := logHeight₁_eq y
  rw [core_arithmetic_le_lem_2380] at hh
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := inf_place_log_eq_zero_of_fin_place_lem_4 hy S h_step_hyp_3070
  have p1 := inf_place_log_eq_zero_of_fin_place_lem_4 h_step_hyp_28336 S hS1
  have hinf : ∀ w : InfinitePlace F, (w.mult : ℝ) * log (min (w y) (w (1 - y))) ≤
      w.mult * log (w y) + w.mult * log (w (1 - y)) - w.mult * log⁺ (w y) + w.mult * log 2 := by
    intro w
    have ha : 0 < w y := w.pos_iff.mpr hy
    have hb : 0 < w (1 - y) := w.pos_iff.mpr h_step_hyp_28336
    have hm : log⁺ (w y) - log 2 ≤ log (max (w y) (w (1 - y))) := by
      rw [posLog_eq_log_max_one ha.le, ← log_div (by positivity) two_ne_zero]
      exact log_le_log (by positivity) (witt_subspace_le_of_inf_place_lem_28 w y)
    rw [witt_subspace_eq_lem_1940 ha hb]
    nlinarith [InfinitePlace.one_le_mult (w := w)]
  have hfin : ∀ P : FinitePlace F, log (min (P y) (P (1 - y))) ≤
      log (P y) + log (P (1 - y)) - log⁺ (P y) := by
    intro P
    have ha : 0 < P y := FinitePlace.pos_iff.mpr hy
    have hb : 0 < P (1 - y) := FinitePlace.pos_iff.mpr h_step_hyp_28336
    rw [witt_subspace_eq_lem_1940 ha hb, posLog_eq_log_max_one ha.le]
    have := log_le_log (by positivity) (witt_subspace_le_of_fin_place_lem_42 P y)
    linarith
  have sum_eq_lem_636 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hinf w
  have sf := Finset.sum_le_sum fun P (_ : P ∈ S) => hfin P
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at sum_eq_lem_636 sf
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_eq_hyp_7622 : (finrank ℚ F : ℝ) * ht y = Height.logHeight₁ y := by
    simp only [AbcStatement.ht]; field_simp
  rw [log_supp_eq_of_matrix_lem, mul_sub, h_eq_hyp_7622, hh]
  rw [h_step_hyp_6248] at sum_eq_lem_636
  nlinarith [log_two_lt_d9]

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.One Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

namespace PolynomialRingsNs228

theorem polynomial_rings_eq_of_mvpoly_poly_lem_164 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A)
    (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_718 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ}
    {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_164, h, map_smul]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_310 {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f)
    (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_718 h, Algebra.smul_def, map_pow, map_natCast]

theorem deriv_eq_of_mvpoly_poly_lem_92 {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_eq_of_mvpoly_poly_lem_302 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem polynomial_rings_le_lem_1816 (d : ℕ) : 2 * (d + 1).factorial ≤ wittSubspaceDef_38 d := by
  unfold wittSubspaceDef_38
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end PolynomialRingsNs228

open PolynomialRingsNs228 in
theorem polynomial_rings_eq_lem_986 : PolynomialRingsNs228 := by
  intro hS hG d
  set 𝒮 := linearRecurrenceDef_122 (X : Fin d → MvPolynomial (Fin d) ℚ) with h_mem_hyp_212
  have log_height_finrank_log_le_lem_8 : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, ConvexMeasurePermNs 2 (wittSubspaceDef_38 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, ConvexMeasurePermNs 2 (wittSubspaceDef_38 d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (log_height_finrank_log_le_lem_8.2 _ (List.get_mem _ _)).2
  choose ξ h_step_hyp_62314 hξ using hF
  refine ⟨𝒮.length, ξ, log_height_finrank_log_le_lem_8.1.trans (polynomial_rings_le_lem_1816 d), fun i => h_step_hyp_62314 i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 core_arithmetic_eq_lem_15176 h_mem_hyp_3662
  set a := coeffDef_90 k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 core_arithmetic_eq_lem_15176 ?_ ?_
  · intro cc
    obtain ⟨γ, h_le_hyp_8336, hγ⟩ := h_mem_hyp_3662 cc
    refine ⟨γ, h_le_hyp_8336, ?_⟩
    intro g hg hg0
    have h_step_hyp_55442 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h_mem_hyp_212, ← hS.1, ← h_step_hyp_55442]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have matrix_linear_exists_lem_288 : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (h_le_hyp_8336 l).1.symm
    have witt_subspace_eq_zero_lem_174 : aeval a (ξ i) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_310 (hξ i), matrix_linear_exists_lem_288, ← coeff_eq_of_mvpoly_poly_lem_302, hg0, mul_zero]
    have h := hγ i witt_subspace_eq_zero_lem_174
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert polynomial_rings_eq_of_mvpoly_poly_lem_718 (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left
        (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf core_arithmetic_eq_zero_lem_46
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := polynomial_rings_eq_of_mvpoly_poly_lem_310 (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc core_arithmetic_eq_zero_lem_46⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      polynomial_rings_eq_of_mvpoly_poly_lem_310 (deriv_eq_of_mvpoly_poly_lem_92 (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', polynomialRingsDef_630, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end Arithmetic2.RelativeForm

end
