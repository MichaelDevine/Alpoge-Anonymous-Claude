import Proofs.NumberField.NumberFieldPlaceMvpoly133

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.aux_sym_10058

namespace AuxNs2122

variable {F : Type} [Field F] [NumberField F]

theorem iff_of_place_lem_10 (P : FinitePlace F) (x y : F) :
    P x ≤ P y ↔ P.maximalIdeal.valuation F x ≤ P.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq P x, ← FinitePlace.norm_embedding_eq P y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P.maximalIdeal)).le_iff_le

theorem iff_of_place_lem_21 (P : FinitePlace F) (x y : F) :
    P x < P y ↔ P.maximalIdeal.valuation F x < P.maximalIdeal.valuation F y := by
  simpa only [not_le] using (iff_of_place_lem_10 P y x).not

theorem exp_eq_lem_13 (P : FinitePlace F) {x : F} {n : ℤ} (hx : x ≠ 0) (h : order P x = n) :
    P.maximalIdeal.valuation F x = WithZero.exp (-n) := by
  have aux_sym_6589 : P.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [← WithZero.exp_log aux_sym_6589, ← h, order, neg_neg]

theorem aux_sym_375 (P : FinitePlace F) : order P (0 : F) = 0 := by
  simp [order]

variable {k : Type} [Field k] [NumberField k] [Algebra k F]

theorem lt_of_place_lem_11 {w : FinitePlace k} {π : k} (hπ : order w π = 1) : w π < 1 := by
  have h0 : π ≠ 0 := by rintro rfl; simp [aux_sym_375] at hπ
  rw [← map_one w, iff_of_place_lem_21, exp_eq_lem_13 w h0 hπ, map_one, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num

theorem le_of_place_lem_29 {w : FinitePlace k} {π : k} (hπ : order w π = 1) (n : ℤ)
    (hn : w (n : k) < 1) : w (n : k) ≤ w π := by
  have h0 : π ≠ 0 := by rintro rfl; simp [aux_sym_375] at hπ
  have hcast : ((n : 𝓞 k) : k) = (n : k) := by simp
  rw [iff_of_place_lem_10, exp_eq_lem_13 w h0 hπ, ← hcast,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hmem : (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), ← map_one
      (w.maximalIdeal.valuation k), ← iff_of_place_lem_21, map_one]
    simpa using hn
  have := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd w.maximalIdeal
      (n : 𝓞 k) 1).mpr
    (by rw [pow_one]; exact Ideal.dvd_span_singleton.mpr hmem)
  simpa using this

theorem lt_of_place_alg_hom_lem {P : FinitePlace F} {w : FinitePlace k} {π : k} {e : ℤ}
    (hP : auxDef_100 P w) (hπ : order w π = 1) (he : order P (algebraMap k F π) = e) :
    0 < e ∧ P.maximalIdeal.asIdeal ^ (e.toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  obtain ⟨m, hm, h_step_5868⟩ := hP
  have h0 : π ≠ 0 := by rintro rfl; simp [aux_sym_375] at hπ
  have h_step_51736 : algebraMap k F π ≠ 0 := (map_ne_zero _).mpr h0
  have aux_sym_10432 := exp_eq_lem_13 P h_step_51736 he
  have hlt : P (algebraMap k F π) < 1 := by
    rw [h_step_5868]; exact pow_lt_one₀ (apply_nonneg w π) (lt_of_place_lem_11 hπ) hm.ne'
  have h_step_1284 : 0 < e := by
    rw [← map_one P, iff_of_place_lem_21, aux_sym_10432, map_one, ← WithZero.exp_zero,
      WithZero.exp_lt_exp] at hlt
    omega
  refine ⟨h_step_1284, ?_⟩
  have hmax : (P.maximalIdeal.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ _
  have hdvd : P.maximalIdeal.asIdeal ^ e.toNat ∣
      (P.maximalIdeal.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 F)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    intro n hn
    rw [Ideal.under, Ideal.mem_comap] at hn
    rw [Ideal.mem_comap]
    simp only [algebraMap_int_eq, eq_intCast] at hn ⊢
    have h_step_27243 : P (n : F) < 1 := by
      have := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)
        P.maximalIdeal (n : 𝓞 F)).mpr hn
      rw [← map_one P, iff_of_place_lem_21, map_one]
      simpa using this
    have h_step_10240 : P (n : F) = w (n : k) ^ m := by
      rw [← h_step_5868, map_intCast (algebraMap k F)]
    have hwn : w (n : k) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      exact absurd (h_step_10240 ▸ h_step_27243) (not_lt.mpr (one_le_pow₀ hc))
    have hle : P (n : F) ≤ P (algebraMap k F π) := by
      rw [h_step_10240, h_step_5868]
      exact pow_le_pow_left₀ (apply_nonneg w _) (le_of_place_lem_29 hπ n hwn) m
    rw [iff_of_place_lem_10, aux_sym_10432] at hle
    have hcast : ((n : 𝓞 F) : F) = (n : F) := by simp
    rw [← hcast, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hle' : P.maximalIdeal.intValuation (n : 𝓞 F) ≤ WithZero.exp (-(e.toNat : ℤ)) := by
      rwa [Int.toNat_of_nonneg h_step_1284.le]
    exact Ideal.dvd_span_singleton.mp
      ((IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd _ _ _).mp hle')
  exact pow_sub_one_dvd_differentIdeal ℤ P.maximalIdeal.asIdeal e.toNat
    (Ideal.under_ne_bot ℤ P.maximalIdeal.ne_bot) hdvd

theorem aux_lem_14602 {P Q : FinitePlace F} (h : P ≠ Q) (a b : ℕ) :
    IsCoprime (P.maximalIdeal.asIdeal ^ a) (Q.maximalIdeal.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne P.maximalIdeal.isMaximal
    Q.maximalIdeal.isMaximal fun h' => h (FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext h')))).pow

theorem ideal_log_le_of_finset_lem_9 (s : Finset (FinitePlace F)) (a : FinitePlace F → ℕ)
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

end AuxNs2122

open AuxNs2122 in
theorem aux_lem_16518 : AuxNs2122 := by
  intro k F _ _ _ _ _ s e h
  have key : ∀ P ∈ s,
      0 < e P ∧ P.maximalIdeal.asIdeal ^ ((e P).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro P hP
    obtain ⟨w, π, h_step_5868, hπ, he⟩ := h P hP
    exact lt_of_place_alg_hom_lem h_step_5868 hπ he
  have hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ ((e P).toNat - 1)) ∣ differentIdeal ℤ (𝓞 F) :=
    Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => aux_lem_14602 hPQ _ _) fun P hP => (key P hP).2
  have hsum := ideal_log_le_of_finset_lem_9 s (fun P => (e P).toNat - 1) hdvd
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [numberFieldFinrankLogDef_102, mul_div_cancel₀ _ hd]
  refine (Finset.sum_congr rfl fun P hP => ?_).trans_le hsum
  have h1 : 1 ≤ (e P).toNat := by have := (key P hP).1; omega
  rw [Nat.cast_sub h1, Nat.cast_one]
  congr 2
  exact_mod_cast (Int.toNat_of_nonneg (key P hP).1.le).symm

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Real Module Function
open aux_sym_4157 (ht)

namespace AuxNs1297

variable {F : Type} [Field F] [NumberField F]

theorem log_eq_lem_58 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (min a b) = log a + log b - log (max a b) := by
  have h := congrArg log (min_mul_max a b)
  rw [log_mul (lt_min ha hb).ne' (lt_max_of_lt_left ha).ne', log_mul ha.ne' hb.ne'] at h
  linarith

omit [NumberField F] in
theorem le_of_place_lem_62 (w : InfinitePlace F) (y : F) :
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

theorem le_of_place_lem_45 (P : FinitePlace F) (y : F) : max 1 (P y) ≤ max (P y) (P (1 - y)) := by
  have h := P.add_le y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact max_le h (le_max_left _ _)

theorem place_log_eq_zero_lem {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F))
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

end AuxNs1297

open AuxNs1297 in
theorem aux_decl_981 : AuxNs1297 := by
  intro F _ _ y hy hy1
  classical
  have h_step_25047 : (1 : F) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  set S : Finset (FinitePlace F) := (FinitePlace.hasFiniteMulSupport hy).toFinset ∪
    (FinitePlace.hasFiniteMulSupport h_step_25047).toFinset with h_step_38171
  have h_step_2653 : mulSupport (fun P : FinitePlace F => P y) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hS1 : mulSupport (fun P : FinitePlace F => P (1 - y)) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hout : ∀ P, P ∉ S → P y = 1 ∧ P (1 - y) = 1 := fun P hP =>
    ⟨not_not.mp fun h => hP (h_step_2653 h), not_not.mp fun h => hP (hS1 h)⟩
  have aux_sym_10909 : ∑ᶠ P : FinitePlace F, log (min (P y) (P (1 - y))) =
      ∑ P ∈ S, log (min (P y) (P (1 - y))) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    obtain ⟨a, b⟩ := hout P h
    exact hP (by simp [a, b])
  have aux_sym_3926 : ∑ᶠ P : FinitePlace F, log⁺ (P y) = ∑ P ∈ S, log⁺ (P y) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    exact hP (by simp [(hout P h).1])
  have hh := logHeight₁_eq y
  rw [aux_sym_3926] at hh
  have aux_sym_10818 := place_log_eq_zero_lem hy S h_step_2653
  have p1 := place_log_eq_zero_lem h_step_25047 S hS1
  have hinf : ∀ w : InfinitePlace F, (w.mult : ℝ) * log (min (w y) (w (1 - y))) ≤
      w.mult * log (w y) + w.mult * log (w (1 - y)) - w.mult * log⁺ (w y) + w.mult * log 2 := by
    intro w
    have ha : 0 < w y := w.pos_iff.mpr hy
    have hb : 0 < w (1 - y) := w.pos_iff.mpr h_step_25047
    have hm : log⁺ (w y) - log 2 ≤ log (max (w y) (w (1 - y))) := by
      rw [posLog_eq_log_max_one ha.le, ← log_div (by positivity) two_ne_zero]
      exact log_le_log (by positivity) (le_of_place_lem_62 w y)
    rw [log_eq_lem_58 ha hb]
    nlinarith [InfinitePlace.one_le_mult (w := w)]
  have hfin : ∀ P : FinitePlace F, log (min (P y) (P (1 - y))) ≤
      log (P y) + log (P (1 - y)) - log⁺ (P y) := by
    intro P
    have ha : 0 < P y := FinitePlace.pos_iff.mpr hy
    have hb : 0 < P (1 - y) := FinitePlace.pos_iff.mpr h_step_25047
    rw [log_eq_lem_58 ha hb, posLog_eq_log_max_one ha.le]
    have := log_le_log (by positivity) (le_of_place_lem_45 P y)
    linarith
  have aux_sym_2891 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hinf w
  have sf := Finset.sum_le_sum fun P (_ : P ∈ S) => hfin P
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at aux_sym_2891 sf
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_step_43670 : (finrank ℚ F : ℝ) * ht y = Height.logHeight₁ y := by
    simp only [aux_sym_4157.ht]; field_simp
  rw [aux_sym_10909, mul_sub, h_step_43670, hh]
  rw [h_step_5457] at aux_sym_2891
  nlinarith [log_two_lt_d9]

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.One aux_sym_5167.aux_sym_10678.AuxNs6472

namespace AuxNs763

theorem aeval_eq_of_mvpoly_lem_29 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A)
    (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_eq_of_mvpoly_lem_122 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ}
    {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_eq_of_mvpoly_lem_29, h, map_smul]

theorem aeval_eq_of_mvpoly_lem_51 {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f)
    (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aeval_eq_of_mvpoly_lem_122 h, Algebra.smul_def, map_pow, map_natCast]

theorem mvpoly_eq_lem_111 {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_aeval_eq_of_mvpoly_lem_19 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem aux_le_lem_9907 (d : ℕ) : 2 * (d + 1).factorial ≤ aux_sym_471 d := by
  unfold aux_sym_471
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end AuxNs763

open AuxNs763 in
theorem aux_lem_4736 : AuxNs763 := by
  intro hS hG d
  set 𝒮 := listDef_51 (X : Fin d → MvPolynomial (Fin d) ℚ) with h_step_2388
  have aux_sym_2965 : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, aux_sym_270 2 (aux_sym_471 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, aux_sym_270 2 (aux_sym_471 d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (aux_sym_2965.2 _ (List.get_mem _ _)).2
  choose ξ h_step_55180 hξ using hF
  refine ⟨𝒮.length, ξ, aux_sym_2965.1.trans (aux_le_lem_9907 d), fun i => h_step_55180 i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 aux_sym_6589 h_step_47011
  set a := aux_sym_10132 k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 aux_sym_6589 ?_ ?_
  · intro cc
    obtain ⟨γ, h_step_29846, hγ⟩ := h_step_47011 cc
    refine ⟨γ, h_step_29846, ?_⟩
    intro g hg hg0
    have h_step_49089 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h_step_2388, ← hS.1, ← h_step_49089]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have aux_sym_2202 : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (h_step_29846 l).1.symm
    have aux_sym_6647 : aeval a (ξ i) = 0 := by
      rw [aeval_eq_of_mvpoly_lem_51 (hξ i), aux_sym_2202, ← coeff_aeval_eq_of_mvpoly_lem_19, hg0, mul_zero]
    have h := hγ i aux_sym_6647
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aeval_eq_of_mvpoly_lem_122 (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left
        (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf aux_sym_706
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aeval_eq_of_mvpoly_lem_51 (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc aux_sym_706⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aeval_eq_of_mvpoly_lem_51 (mvpoly_eq_lem_111 (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', auxDef_7086, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end aux_sym_5167.AuxNs108

end
