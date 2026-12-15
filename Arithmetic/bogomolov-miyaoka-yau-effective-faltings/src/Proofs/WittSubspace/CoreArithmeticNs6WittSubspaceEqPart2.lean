import Proofs.WittSubspace.CoreArithmeticNs6ChoiceSubmoduleIff
import Proofs.CoreArithmetic.WittSubspaceNs382CoreArithmeticLe

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

open WittSubspaceNs382 PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 in
theorem witt_subspace_eq_lem_1886 : WittSubspaceNs382 := by
  intro h2 hloc hcc hfin hinf hsum h_step_hyp_44314 core_arithmetic_exists_lem_630 hmono F _ _ x θ a b r hr hb hθ h_eq_hyp_7622 hineq
  have norm_le_lem_480 : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ IsDisjointAbsPrimeEventuallyPred a b habc ↔ a * b * (a + b) ∈ v.asIdeal := coprime_disjoint_iff_of_prime_lem a b habc
  have h_step_hyp_34482 := hsum F x θ a b (IsDisjointAbsPrimeEventuallyPred a b habc) (top a b) (matrixLinearDef_792 a b) (low a b) hb hS
    (fun v _ => ⟨convex_measure_le_lem_34 a b v, witt_subspace_eq_of_prime_spectrum_lem_6 a b v⟩) (abs_le_lem_1646 a b)
  dsimp only at h_step_hyp_34482
  obtain ⟨A1, A2, MatrixLinearNs2338, MatrixLinearNs224, PolynomialRingsNs1828⟩ := h_step_hyp_34482
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_sum_hyp_258 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass_2 v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have h_eq_hyp_1056 : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have h_step_hyp_30152 : ∀ v, ∀ i, nat_deg_exists_lem v (![a, b, a + b] i) ≤ nat_deg_exists_lem v (a * b * (a + b)) := by
    intro v i
    rw [artin_galois_ne_zero_lem_4 v (mul_ne_zero ha0 polynomial_rings_eq_lem_496) h_eq_hyp_1056, artin_galois_ne_zero_lem_4 v ha0 polynomial_rings_eq_lem_496]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, matrixLinearDef_792 a b v ≤ nat_deg_exists_lem v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (h_step_hyp_30152 v _)
  have h_sum_le_hyp_138 : 0 ≤ ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (matrixLinearDef_792 a b v : ℝ) * mass_2 v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_sum_hyp_258 v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have h_sum_mem_hyp_22 : ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (matrixLinearDef_792 a b v : ℝ) * mass_2 v ≤
        ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (nat_deg_exists_lem v (a * b * (a + b)) : ℝ) * mass_2 v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (h_sum_hyp_258 v)
    have h1 : (finrank ℚ F : ℝ) * (3 * AbcStatement.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := witt_subspace_le_lem_4 r (by omega)
  have hk := combinatorics_graph_le_lem_38 r (by omega)
  have h_ne_zero_hyp_2022 : 0 ≤ θ := le_trans (log_height_ne_zero_lem_4 a) hb.le.1
  choose t ht using core_arithmetic_eventually_of_abs_lem hcc norm_le_lem_480 hfin hinf hb h4 (IsDisjointAbsPrimeEventuallyPred a b habc) hS
  refine ⟨⟨θ, mvpolyPolyIdealDef r, core_arithmetic_nonempty_lem a b t, (fun f => f.mvpolyPolyAbsDef_2), (fun f => f.lead ^ power_2 r),
      (fun f => power_2 r * f.wittSubspaceDef_44), (fun f ψ => ∏ s, f.sum_eq_lem_32 s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.polynomialRingsDef_520 s), use hcc norm_le_lem_480 θ a b (IsDisjointAbsPrimeEventuallyPred a b habc) t,
      IsDisjointAbsPrimeEventuallyPred a b habc, IsSubmoduleIffPred hcc norm_le_lem_480 a b, up hcc norm_le_lem_480 θ a b t, (fun v => .inr (low a b v)),
      matrixLinearDef_886 hcc norm_le_lem_480 θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, combinatorics_graph_exists_lem_6 r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (h_step_hyp_44314 r (power_2 r) (wittSubspaceDef_764 r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨ideal_norm_ideal_ne_zero_lem_12 h2 hloc hb.mem.1, by simpa [core_arithmetic_nonempty_lem, mvpolyPolyIdealDef] using hb.le.1⟩
      · exact ⟨ideal_norm_ideal_ne_zero_lem_12 h2 hloc hb.mem.2, by simpa [core_arithmetic_nonempty_lem, mvpolyPolyIdealDef] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [core_arithmetic_nonempty_lem, mvpolyPolyIdealDef] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(h_step_hyp_44314 r (power_2 r) (wittSubspaceDef_764 r) f hT hk).2.1, ?_⟩
    rw [mvpoly_poly_ideal_eq_lem_38 a b t f (witt_subspace_eq_lem_2150 f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(h_step_hyp_44314 r (power_2 r) (wittSubspaceDef_764 r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (witt_subspace_ne_zero_lem_16 θ a b t (ht f).1)
    · rw [map_pow]
      calc logHeightFinrankDef_2 (aeval (core_arithmetic_nonempty_lem a b t) f.lead ^ power_2 r) ≤ power_2 r * logHeightFinrankDef_2 (aeval (core_arithmetic_nonempty_lem a b t) f.lead) := log_height_eq_lem_48 _ _
        _ ≤ power_2 r * (f.wittSubspaceDef_44 * θ) := by gcongr; exact witt_subspace_le_lem_1178 θ a b t (ht f).1 h_ne_zero_hyp_2022
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(h_step_hyp_44314 r (power_2 r) (wittSubspaceDef_764 r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (sum_prod_eq_lem_104 _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, mvpoly_poly_ideal_eq_lem_38 a b t f (witt_subspace_lt_lem_64 f s)]
    refine (log_height_eq_lem_48 _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v core_arithmetic_eq_lem_15176 ψ hψ
    show _ ∈ v.asIdeal ^ ⌈sumDef_242 hcc norm_le_lem_480 θ a b t (IsSubmoduleIffPred hcc norm_le_lem_480 a b v) (.inl v)⌉₊
    generalize hf : IsSubmoduleIffPred hcc norm_le_lem_480 a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨core_arithmetic_eq_lem_15176, hf⟩
    have coeff_ne_zero_of_val_lem : ∀ s, aeval (matrixDef_458 a b (t f)) (f.sum_eq_lem_32 s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply inf_place_ideal_ne_zero_of_prime_spectrum_lem
    have heq : aeval (core_arithmetic_nonempty_lem a b t) (∏ s, f.sum_eq_lem_32 s ^ (ψ s : ℕ)) =
        ∏ s, aeval (matrixDef_458 a b (t f)) (f.sum_eq_lem_32 s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, mvpoly_poly_ideal_eq_lem_38 a b t f (witt_subspace_lt_lem_64 f s)]
    rw [heq, sum_prod_mem_lem_162 v _ _ (fun s => pow_ne_zero _ (coeff_ne_zero_of_val_lem s))]
    simp only [artin_galois_eq_lem_18 v (coeff_ne_zero_of_val_lem _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (matrixLinearDef_886 hcc norm_le_lem_480 θ a b t v + _) ≤ _
    unfold matrixLinearDef_886
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have coeff_ne_zero_of_val_lem : ∀ s, ((aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (coeff_ne_zero_of_val_lem s)
    have heq : aeval (core_arithmetic_nonempty_lem a b t) (∏ s, WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, mvpoly_poly_ideal_eq_lem_38 a b t _ (witt_subspace_lt_lem_64 _ s)]
    have hlead : WittSubspaceNs76.lead (Sum.inr j : WittSubspaceNs76 r) = WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) 5 := by
      simp [WittSubspaceNs76.lead, WittSubspaceNs76.tensor_liouville_prop_lem_2, WittSubspaceNs76.shift, WittSubspaceNs76.e, WittSubspaceNs76.sum_eq_lem_32]
    have heq' : aeval (core_arithmetic_nonempty_lem a b t) (WittSubspaceNs76.lead (Sum.inr j : WittSubspaceNs76 r) ^ power_2 r) =
        aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) 5) ^ power_2 r := by
      rw [map_pow, mvpoly_poly_ideal_eq_lem_38 a b t _ (witt_subspace_le_lem_34 _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have diff_on_diff_exists_lem_8 : ∀ s, Real.log (v ((aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.sum_eq_lem_32 (Sum.inr j : WittSubspaceNs76 r) s) : 𝓞 F) : F)) =
        WittSubspaceNs76.polynomialRingsDef_520 (Sum.inr j : WittSubspaceNs76 r) s * θ - absDef_262 θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [diff_on_diff_exists_lem_8]
    have hlo : WittSubspaceNs76.wittSubspaceDef_810 (Sum.inr j : WittSubspaceNs76 r) (absDef_262 θ a b t (.inr j) (.inr v)) = absDef_262 θ a b t (.inr j) (.inr v) 5 := by
      simp [WittSubspaceNs76.wittSubspaceDef_810, WittSubspaceNs76.e]
    have h_log_height_eq_hyp_10 : (WittSubspaceNs76.wittSubspaceDef_44 (Sum.inr j : WittSubspaceNs76 r) : ℝ) = WittSubspaceNs76.polynomialRingsDef_520 (Sum.inr j : WittSubspaceNs76 r) 5 := by
      simp [WittSubspaceNs76.wittSubspaceDef_44, WittSubspaceNs76.shift, WittSubspaceNs76.e, WittSubspaceNs76.polynomialRingsDef_520, WittSubspaceNs76.mvpolyPolyIdealDef]
    rw [hlo]
    push_cast
    rw [h_log_height_eq_hyp_10]
    have h2 : ∑ s, (ψ s : ℝ) * (WittSubspaceNs76.polynomialRingsDef_520 (Sum.inr j : WittSubspaceNs76 r) s * θ - absDef_262 θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * WittSubspaceNs76.polynomialRingsDef_520 (Sum.inr j : WittSubspaceNs76 r) s) * θ - ∑ s, (ψ s : ℝ) * absDef_262 θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : discrFinrankLogDef_4 F ≤ θ := by
      have h := hb.le.2.2.2
      unfold idealFinrankLogDef_2 at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact core_arithmetic_prop_of_abs_sum_lem_6 _ h_sum_hyp_258 (fun v => by positivity) (log_le_of_inf_place_lem_10 hcc norm_le_lem_480 θ a b _ t ht)
      (fun v core_arithmetic_eq_lem_15176 => core_arithmetic_le_lem_72 hcc norm_le_lem_480 θ a b _ t ht v core_arithmetic_eq_lem_15176 (prime_spectrum_ideal_prime_le_lem_2 v habc ((hS v).1 core_arithmetic_eq_lem_15176)) (hex v))
      (log_abs_le_of_inf_place_lem_2 hcc norm_le_lem_480 θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) MatrixLinearNs2338 PolynomialRingsNs1828 hR h4
      (by exact_mod_cast witt_subspace_le_lem_4 r (by omega)) (by positivity) hd.le (core_arithmetic_le_lem_2408 r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (log_le_of_inf_place_lem_10 hcc norm_le_lem_480 θ a b _ t ht v)
    have hT' : (power_2 r : ℝ) = 100000 * r := by unfold power_2; push_cast; ring
    have hF := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => mul_le_mul_of_nonneg_right
      (witt_subspace_le_of_prime_spectrum_lem_8 hcc norm_le_lem_480 θ a b (IsDisjointAbsPrimeEventuallyPred a b habc) t ht v core_arithmetic_eq_lem_15176) (h_sum_hyp_258 v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (log_le_of_inf_place_lem_6 hcc norm_le_lem_480 θ a b (IsDisjointAbsPrimeEventuallyPred a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (primeSpectrumPrimeSpectrumDef hcc norm_le_lem_480 a b v : ℝ) * mass_2 v ≤
        r * ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, ((min (matrixLinearDef_792 a b v) 1 : ℕ) : ℝ) * mass_2 v +
        (r + 2) * ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (idealPrimeSpectrumDef v : ℝ) * mass_2 v + ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (matrixLinearDef_792 a b v : ℝ) * mass_2 v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ IsDisjointAbsPrimeEventuallyPred a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (convex_measure_mem_lem_332 hcc norm_le_lem_480 a b v).2.2 : (r : ℝ) * (primeSpectrumPrimeSpectrumDef hcc norm_le_lem_480 a b v : ℝ) ≤
          r * ((min (matrixLinearDef_792 a b v) 1 : ℕ) : ℝ) + (r + 2) * (idealPrimeSpectrumDef v : ℝ) + (matrixLinearDef_792 a b v : ℝ)) (h_sum_hyp_258 v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set IsMatrixLinearExistsPred296 := ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (matrixLinearDef_792 a b v : ℝ) * mass_2 v with h_step_hyp_20862
    set ComplexAnalyticNs198 := ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (nat_deg_exists_lem v (![b, a, a] (top a b v)) : ℝ) * mass_2 v with h_step_hyp_21446
    set SL := ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (primeSpectrumPrimeSpectrumDef hcc norm_le_lem_480 a b v : ℝ) * mass_2 v with h_step_hyp_54622
    set h_sum_mem_hyp_12 := ∑ v ∈ IsDisjointAbsPrimeEventuallyPred a b habc, (nat_deg_exists_lem v (a * b * (a + b)) : ℝ) * mass_2 v with h_step_hyp_27414
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with h_step_hyp_6062
    have G := witt_subspace_le_lem_630 r (finrank ℚ F) (AbcStatement.ht x) θ (AbcStatement.logarithmicRadical x) (discrFinrankLogDef_4 F) _ _ _ _ _ _ _ hr' hd hθ h_eq_hyp_7622 hineq
      h_sum_le_hyp_138 hP hL MatrixLinearNs224 PolynomialRingsNs1828 A1 A2 MatrixLinearNs2338
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value IsMatrixLinearExistsPred296 ComplexAnalyticNs198 SL h_sum_mem_hyp_12 PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P h_le_hyp_1738 hP
    have prop_fld_1940 := submodule_le_of_witt_mvpoly_lem r (by omega)
    have h_prime_mem_hyp_6 : power_2 r * wittSubspaceDef_864 r < p := by have := abelian_heights_le_lem_1142 r (by omega); omega
    have hp2 : p ≠ 2 := by have := abelian_heights_le_lem_1142 r (by omega); unfold power_2 at this h_prime_mem_hyp_6; omega
    have h_eq_hyp_4996 : P ∈ IsSubmoduleAbsLePred p _ (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 3 := by
      have h3 := (core_arithmetic_exists_lem_630 p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := tot_deg_le_lem_36 r (by omega) (.inr 0 : WittSubspaceNs76 r); omega) (h_le_hyp_1738 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := abs_mem_lem_232 h_eq_hyp_4996 (power_2 r)
      rw [supp_iff_lem_50] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (power_2 r : ℝ) * 3 ≤ wittSubspaceDef_764 r := by exact_mod_cast (by
          have h_dvd_hyp_98 : 3 ≤ wittSubspaceDef_864 r := by unfold wittSubspaceDef_864; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := abelian_heights_le_lem_1142 r (by omega)
          have := Nat.mul_le_mul_left (power_2 r) h_dvd_hyp_98
          omega : power_2 r * 3 ≤ wittSubspaceDef_764 r)
      exact_mod_cast this
    · have hO := core_arithmetic_exists_lem_630 p r f {w : Place F // absDef_138 hcc norm_le_lem_480 a b (IsDisjointAbsPrimeEventuallyPred a b habc) f w}
        (fun w => absDef_262 θ a b t f w.1) (fun w => wittSubspaceDef_534 hcc norm_le_lem_480 θ a b t f w.1) (B f.matrixDef_10) (A f.matrixDef_10) hp2
        (by have := tot_deg_le_lem_36 r (by omega) f; omega) (h_le_hyp_1738 _) (fun w => witt_subspace_prop_lem_100 hcc norm_le_lem_480 θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (CoreArithmeticNs2806 r) (WittSubspaceNs76 r) {w : Place F // absDef_138 hcc norm_le_lem_480 a b (IsDisjointAbsPrimeEventuallyPred a b habc) f w} (mvpolyPolyIdealDef r)
        (fun f => f.mvpolyPolyAbsDef_2) f.sum_eq_lem_32 f.polynomialRingsDef_520 (fun w => absDef_262 θ a b t f w.1) (wittSubspaceDef_864 r) (power_2 r) (wittSubspaceDef_764 r)
        (250000 * r + 1 + power_2 r * f.wittSubspaceDef_44) (f.wittSubspaceDef_44 + 5 / 2 + 1 / (2 * p))
        (fun w => f.wittSubspaceDef_810 (absDef_262 θ a b t f w.1) + wittSubspaceDef_534 hcc norm_le_lem_480 θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * absDef_262 θ a b t f w.1 1) f.lead P (use hcc norm_le_lem_480 θ a b (IsDisjointAbsPrimeEventuallyPred a b habc) t f)
        (fun w s => (witt_subspace_prop_lem_100 hcc norm_le_lem_480 θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (h_step_hyp_44314 r (power_2 r) (wittSubspaceDef_764 r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ prop_fld_1940 ?_
      · have hp' : (power_2 r : ℝ) < p := by exact_mod_cast h_prime_mem_hyp_6.trans_le' (Nat.le_mul_of_pos_right _ (by unfold wittSubspaceDef_864; positivity))
        have h1 : (power_2 r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ power_2 r)])]; linarith
        have hT' : (power_2 r : ℝ) = 100000 * r := by unfold power_2; push_cast; ring
        have e1 : (power_2 r : ℝ) * (f.wittSubspaceDef_44 + 5 / 2 + 1 / (2 * p)) =
            power_2 r * f.wittSubspaceDef_44 + 250000    * r + power_2 r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have h_le_hyp_1830 := (witt_subspace_prop_lem_100 hcc norm_le_lem_480 θ a b _ t ht f w hw).nonneg 1
        have hp' : (power_2 r : ℝ) ≤ p := by
          exact_mod_cast (h_prime_mem_hyp_6.trans_le' (Nat.le_mul_of_pos_right _ (by unfold wittSubspaceDef_864; positivity))).le
        have h_lt_hyp_1728 : (0 : ℝ) < power_2 r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * power_2 r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (power_2 r : ℝ) * ((1 / 2 - 1 / (2 * power_2 r)) * absDef_262 θ a b t f w 1) ≤
            power_2 r * ((1 / 2 - 1 / (2 * p)) * absDef_262 θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_1830) h_lt_hyp_1728.le
        unfold sumDef_242
        simp only at h
        nlinarith [key, h]

end Arithmetic2.Flat.CoreArithmeticNs6
