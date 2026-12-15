module
public import Proofs.AbelianHeights.DataWittPoly
import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma log_height_eq_lem_56 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma log_height_finrank_eq_lem_74 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L'), algebraMap L L' x] / finrank ℚ L' =
      logHeight ![(1 : L), x] / finrank ℚ L := by
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have core_arithmetic_eq_lem_15176 : algebraMap L L' ∘ ![(1 : L), x] = ![(1 : L'), algebraMap L L' x] := by
    funext i
    fin_cases i <;> simp
  have h := Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34 (L' := L') ![(1 : L), x]
  rw [core_arithmetic_eq_lem_15176] at h
  have h_finrank_le_hyp_120 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have he : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  rw [h, ← Module.finrank_mul_finrank ℚ L L']
  push_cast
  field_simp

private lemma log_height_le_lem_86 {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [log_height_eq_lem_56]
  exact logHeight₁_mul_le x y

private lemma log_height_eq_lem_42 {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [log_height_eq_lem_56]
  exact logHeight₁_pow x m

private lemma log_height_eq_lem_44 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [log_height_eq_lem_56]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma abs_le_lem_2018 (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

private lemma supp_prod_le_lem [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma supp_coeff_le_of_mvpoly_poly_lem_42 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (abs_le_lem_2018 v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_4 {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine core_arithmetic_eq_lem_15176.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    core_arithmetic_eq_lem_15176.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section IsPrimeSpectrumIdealNormIdealExistsPred50

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma combinatorics_graph_prop_lem_610 {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma combinatorics_graph_prop_lem_1436 {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (h_mem_hyp_368 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have SchemesCurvesNs450 := combinatorics_graph_prop_lem_610 hx
  have IsCoreArithmeticExistsPred90 := combinatorics_graph_prop_lem_610 hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v core_arithmetic_eq_lem_15176 => Real.iSup_le (h_mem_hyp_368 v core_arithmetic_eq_lem_15176) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow SchemesCurvesNs450]
    exact finprod_le_finprod₀ IsCoreArithmeticExistsPred90 (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (SchemesCurvesNs450.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end IsPrimeSpectrumIdealNormIdealExistsPred50

private lemma log_height_sum_le_lem {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
    (x : σ → K) :
    logHeight (fun o : Option σ => o.elim 1 x) ≤ ∑ i, logHeight ![(1 : K), x i] := by
  classical
  let f : Option σ → σ → Fin 2 := fun o a => o.elim 0 fun i => if a = i then 1 else 0
  have hY : (fun o : Option σ => o.elim 1 x) =
      (fun I : σ → Fin 2 => ∏ a, ![(1 : K), x a] (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hY]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  exact logHeight_fun_prod_eq (x := fun a => ![(1 : K), x a]) fun a h => by
    simpa using congr_fun h 0

private lemma LogHeightFinrankTotDegStruct {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [NumberField K] (x : σ → K),
      logHeight ![(1 : K), aeval x P] ≤
        finrank ℚ K * B + P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨Real.log B, Real.log_nonneg hB1, fun K _ _ x => ?_⟩
  set X : Option σ → K := fun o => o.elim 1 x with hX
  have h_step_hyp_61424 : X ≠ 0 := fun h => one_ne_zero (congr_fun h none)
  set N := P.totalDegree
  have hM : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (X o) := fun v =>
    le_trans (by simp [X]) (Finite.le_ciSup (fun o => v (X o)) none)
  have hmono : ∀ v : AbsoluteValue K ℝ, ∀ d ∈ P.support,
      v (∏ i ∈ d.support, x i ^ d i) ≤ (⨆ o, v (X o)) ^ N := by
    intro v d hd
    have hM1 := hM v
    have hρ : ∀ i, v (x i) ≤ ⨆ o, v (X o) := fun i =>
      Finite.le_ciSup (fun o => v (X o)) (some i)
    refine (supp_prod_le_lem v hρ d).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hM1 ?_
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have h_mem_hyp_368 : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ B * (⨆ o, v (X o)) ^ N := by
    intro v _ j
    have hM1 := hM v
    have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ (⨆ o, v (X o)) ^ N := one_le_pow₀ hM1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (supp_coeff_le_of_mvpoly_poly_lem_42 v P x (hmono v)).trans ?_
      gcongr
      linarith
  have hnon : ∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ (⨆ o, v (X o)) ^ N := by
    intro v core_arithmetic_eq_lem_15176 j
    have hM1 := hM v
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      exact one_le_pow₀ hM1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact combinatorics_graph_le_of_mvpoly_poly_lem_4 (AdmissibleAbsValues.isNonarchimedean v core_arithmetic_eq_lem_15176) P x
        (pow_nonneg (zero_le_one.trans hM1) _) (hmono v)
  have h := combinatorics_graph_prop_lem_1436 h_step_hyp_61424 ![(1 : K), aeval x P] N hB1 h_mem_hyp_368 hnon
  rw [totalWeight_eq_finrank] at h
  have hl : logHeight ![(1 : K), aeval x P] ≤ finrank ℚ K * Real.log B + N * logHeight X := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
    calc _ ≤ Real.log (B ^ finrank ℚ K * mulHeight X ^ N) := Real.log_le_log (mulHeight_pos _) h
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hX' := log_height_sum_le_lem x
  exact hl.trans (by gcongr)

private lemma val_le_of_prime_spectrum_lem_26 {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

private lemma val_exists_of_prime_spectrum_ideal_lem {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {ι : Type} {q : ℕ} (hq : q.Prime) (u : ι → L)
    (hint : ∀ a, IsIntegral ℤ (u a))
    (hprim : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∃ a, w.valuation L (u a) = 1)
    (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 L')) (hw' : (q : 𝓞 L') ∈ w'.asIdeal) :
    ∃ a, w'.valuation L' (algebraMap L L' (u a)) = 1 := by
  let φ : 𝓞 L →+* 𝓞 L' := algebraMap (𝓞 L) (𝓞 L')
  have hcoe : ∀ r : 𝓞 L, algebraMap (𝓞 L') L' (φ r) = algebraMap L L' (algebraMap (𝓞 L) L r) :=
    fun r => rfl
  have polynomial_rings_eq_lem_1442 : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmem : (q : 𝓞 L) ∈ w'.asIdeal.comap φ := by
    rw [Ideal.mem_comap, map_natCast]
    exact hw'
  have := w'.isPrime
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.comap φ, inferInstance, fun h => polynomial_rings_eq_lem_1442 (by rw [h] at hmem; simpa using hmem)⟩
  obtain ⟨a, ha⟩ := hprim w hmem
  refine ⟨a, ?_⟩
  let r : 𝓞 L := ⟨u a, (mem_integralClosure_iff ℤ L).mpr (hint a)⟩
  have hr : u a = algebraMap (𝓞 L) L r := rfl
  rw [hr, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem] at ha
  rw [hr, ← hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ha

private lemma discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private lemma log_prime_sum_mem_lem_6 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

private lemma abelian_heights_eq_of_mvpoly_poly_lem_80 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w n) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = n := hφ (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  have he : ∑ i ∈ d.support, w i * d i = ∑ i ∈ d.support, d i • w i :=
    Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.mul_comm]
  rw [he]
  ring

private lemma witt_subspace_eq_lem_3406 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.wittPolyDef s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f) := by
  have h : 𝒞.wittPolyDef s t y =
      fun v => algebraMap L L' s ^ 𝒞.mvpolyPolyIdealDef v * 𝒞.abelianHeightsDef_86 t y v := by
    funext v
    rcases v with a | j
    · simp [Cone.wittPolyDef, Cone.abelianHeightsDef_86, Cone.mvpolyPolyIdealDef, map_mul]
    · simp [Cone.wittPolyDef, Cone.abelianHeightsDef_86, Cone.mvpolyPolyIdealDef]
  rw [h]
  exact abelian_heights_eq_of_mvpoly_poly_lem_80 (𝒞.weighted_homog_eq_fld f) _ _

private lemma abs_le_lem_2080 {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (h_step_hyp_61424 : 0 ≤ X)
    (h_mem_hyp_2608 : 0 ≤ Y) (h_diff_hyp : 0 ≤ Z) (hh : h ≤ C * (X + Y + d * Z)) (hX : X / d ≤ a * Λ)
    (hY : Y / d ≤ E * Λ) (IsConvexMeasureExistsPred82 : Z ≤ E * Λ) : h / d ≤ |C| * (a + 2 * E) * Λ := by
  have h1 : h ≤ |C| * (X + Y + d * Z) :=
    hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e : X + Y + d * Z = d * (X / d + Y / d + Z) := by field_simp
  rw [e] at h1
  have h2 : h / d ≤ |C| * (X / d + Y / d + Z) := by
    rw [div_le_iff₀ hd]
    linarith
  calc h / d ≤ |C| * (X / d + Y / d + Z) := h2
    _ ≤ |C| * (a * Λ + E * Λ + E * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (a + 2 * E) * Λ := by ring

private lemma card_sum_le_lem_86 {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

theorem abelian_heights_eq_lem_360 : IsAbelianHeightsEqPred972 := by
  intro h_step_hyp_53352 h_step_hyp_34954 h_step_hyp_43508 h_step_hyp_31478 h_step_hyp_1614 𝒞 g d K C₀ a₀ α
  obtain ⟨c₀, CombinatoricsGraphNs366, hc₀, h_step_hyp_53352⟩ := h_step_hyp_53352 d
  obtain ⟨h_step_hyp_3748, h_eq_hyp_274⟩ := h_step_hyp_34954 d 𝒞.θ
  obtain ⟨h_step_hyp_28114, h_eq_hyp_9354⟩ := h_step_hyp_34954 d 𝒞.Φ
  obtain ⟨CoreArithmeticNs2008, hB⟩ := h_step_hyp_43508 d g 𝒞.Φ
  obtain ⟨_, h_finrank_le_hyp_28⟩ := h_step_hyp_31478 𝒞
  obtain ⟨MatrixLinearNs1104, hD⟩ := h_step_hyp_1614 𝒞 d
  choose IsExpNormExistsPred16 h_le_hyp_2282 h_mem_hyp_3230 using fun f => LogHeightFinrankTotDegStruct (𝒞.W f)
  obtain ⟨E, h_step_hyp_4904, h_step_hyp_9670, h_step_hyp_22614⟩ : ∃ E : ℝ, 0 ≤ E ∧ K + |MatrixLinearNs1104| ≤ E ∧ C₀ + 1 ≤ E :=
    ⟨|K| + |MatrixLinearNs1104| + |C₀| + 1, by positivity, by linarith [le_abs_self K, abs_nonneg C₀],
      by linarith [le_abs_self C₀, abs_nonneg K, abs_nonneg MatrixLinearNs1104]⟩
  have h_step_hyp_21674 : ∀ j, (𝒞.wt j : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := fun j =>
    (Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have h_sum_le_hyp_14 : (1 : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hN : ∀ f, ((𝒞.W f).totalDegree : ℝ) ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := fun f =>
    Finset.single_le_sum (f := fun f => ((𝒞.W f).totalDegree : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ f)
  have val_fld_4070 : 0 ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_sum_le_hyp_110 : ∀ f, IsExpNormExistsPred16 f ≤ ∑ f, IsExpNormExistsPred16 f := fun f =>
    Finset.single_le_sum (f := IsExpNormExistsPred16) (fun f _ => h_le_hyp_2282 f) (Finset.mem_univ f)
  have h_sum_le_hyp_92 : 0 ≤ ∑ f, IsExpNormExistsPred16 f := Finset.sum_nonneg fun f _ => h_le_hyp_2282 f
  obtain ⟨h_step_hyp_36252, h_step_hyp_3598, h_le_hyp_356⟩ : ∃ h_step_hyp_36252 : ℝ, h_step_hyp_36252 = |CombinatoricsGraphNs366| * (0 + 2 * E) ∧ 0 ≤ h_step_hyp_36252 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (by linarith)⟩
  obtain ⟨ConvexMeasureGenNs, h_step_hyp_9172, h_le_hyp_6408⟩ : ∃ ConvexMeasureGenNs : ℝ, ConvexMeasureGenNs = |h_step_hyp_3748| * (Fintype.card 𝒞.θ * |C₀| + 2 * E) ∧ 0 ≤ ConvexMeasureGenNs :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by linarith))⟩
  obtain ⟨LinearRecurrenceNatNs8, h_mvpoly_poly_ne_zero_hyp_6, h_le_hyp_4082⟩ : ∃ LinearRecurrenceNatNs8 : ℝ, LinearRecurrenceNatNs8 = (1 + ∑ j, (𝒞.wt j : ℝ)) * ConvexMeasureGenNs + |C₀| ∧ 0 ≤ LinearRecurrenceNatNs8 :=
    ⟨_, rfl, add_nonneg (mul_nonneg (by linarith) h_le_hyp_6408) (abs_nonneg _)⟩
  obtain ⟨CoreArithmeticNs1612, h_le_hyp_8244, h_le_hyp_12774⟩ : ∃ CoreArithmeticNs1612 : ℝ, CoreArithmeticNs1612 = ∑ f, IsExpNormExistsPred16 f +
      (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * LinearRecurrenceNatNs8) ∧ 0 ≤ CoreArithmeticNs1612 :=
    ⟨_, rfl, add_nonneg h_sum_le_hyp_92 (mul_nonneg val_fld_4070 (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4082))⟩
  obtain ⟨LinearRecurrenceNs138, hCs, h_le_hyp_10382⟩ : ∃ LinearRecurrenceNs138 : ℝ, LinearRecurrenceNs138 = |h_step_hyp_28114| * (Fintype.card 𝒞.Φ * CoreArithmeticNs1612 + 2 * E) ∧ 0 ≤ LinearRecurrenceNs138 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_12774)
      (by linarith))⟩
  obtain ⟨CA, hCA, h_le_hyp_14510⟩ : ∃ CA : ℝ, CA = |CoreArithmeticNs2008| * (Fintype.card 𝒞.Φ * (LinearRecurrenceNs138 + CoreArithmeticNs1612) + 2 * E) ∧
      0 ≤ CA :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg h_le_hyp_10382 h_le_hyp_12774)) (by linarith))⟩
  refine ⟨c₀, h_step_hyp_36252 + ConvexMeasureGenNs + LinearRecurrenceNatNs8 + LinearRecurrenceNs138 + CA, hc₀, ?_⟩
  intro L L' _ _ _ _ _ t y D n S h_step_hyp_58940 hvalid _ matrix_linear_exists_lem_288 hSp _ h_log_sum_mem_hyp_26
  obtain ⟨IsPolyCoeffNatDegLePred6, hgen, hrel, -, matrix_linear_exists_lem_1318, ⟨f₀, hf₀⟩, hdisc⟩ := h_step_hyp_58940
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have matrix_eq_zero_lem_168 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, logHeightFinrankDef_4 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at matrix_linear_exists_lem_288 h_log_sum_mem_hyp_26 hdisc ⊢
  have h_le_hyp_7142 : 1 ≤ Λ := by linarith
  have h_le_hyp_6862 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_finrank_le_hyp_44 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) IsPolyCoeffNatDegLePred6
  have h_finrank_le_hyp_120 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_hyp_136 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_log_abs_le_hyp_2 := discr_abs_le_lem_22 L
  have h_log_abs_le_hyp_10 := discr_abs_le_lem_22 L'
  have h_finrank_le_hyp_168 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg MatrixLinearNs1104]) h_le_hyp_6862)
  have h_log_sum_mem_hyp_16 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right h_step_hyp_22614 h_le_hyp_6862
    nlinarith
  have h_log_abs_hyp_4 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' IsPolyCoeffNatDegLePred6 t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold logHeightFinrankDef_4
      field_simp
    have h_prod_hyp_16 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg h_finrank_le_hyp_120.le h_le_hyp_6862
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_finrank_le_hyp_120).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self MatrixLinearNs1104) P
    have MatrixLinearNs2338 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg MatrixLinearNs1104) P) matrix_linear_eq_zero_lem_1192
    have MatrixLinearNs224 := mul_le_mul_of_nonneg_right h_step_hyp_9670 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_finrank_le_hyp_136, h_prod_hyp_16]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have h_log_sum_mem_hyp_10 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact log_prime_sum_mem_lem_6 S hSp
  have h_step_hyp_9802 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_diff_hyp : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, h_step_hyp_26250, -, h_step_hyp_25792, h_log_height_hyp_22⟩ := h_step_hyp_53352 L h_finrank_le_hyp_44 S'
  obtain ⟨θ', h_step_hyp_51298, -, h_step_hyp_44858, h_step_hyp_34476⟩ := h_step_hyp_53352 L' IsPolyCoeffNatDegLePred6 S'
  rw [h_log_sum_mem_hyp_10] at h_log_height_hyp_22 h_step_hyp_34476
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs matrix_linear_exists_lem_1318) (congr_fun h a₀)
  obtain ⟨l, h_ne_zero_hyp_608, h_integral_hyp_52, h_step_hyp_40318, hlh⟩ := h_eq_hyp_274 L h_finrank_le_hyp_44 (fun a => D.s * t a) hu S'
  rw [h_log_sum_mem_hyp_10] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_integral_hyp_52 a
  set x := 𝒞.wittPolyDef (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, witt_subspace_eq_lem_3406, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero h_ne_zero_hyp_608 hDs)))
  obtain ⟨σ, h_le_hyp_11494, h_step_hyp_63012, h_step_hyp_36264, h_le_hyp_13238⟩ := h_eq_hyp_9354 L' IsPolyCoeffNatDegLePred6 _ hWx S'
  rw [h_log_sum_mem_hyp_10] at h_le_hyp_13238
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_le_hyp_11494] using this
  obtain ⟨A, h_sum_hyp_230, hAint, h_step_hyp_20170⟩ := hB L' IsPolyCoeffNatDegLePred6 _ S' hω h_step_hyp_63012 h_step_hyp_36264
  rw [h_log_sum_mem_hyp_10] at h_step_hyp_20170
  have h_mem_hyp_2646 : logHeight ![(1 : L), l] / finrank ℚ L ≤ ConvexMeasureGenNs * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ |C₀| * Λ := fun a => by
      rw [← log_height_finrank_eq_lem_74 (L' := L')]
      exact (matrix_linear_exists_lem_288 (Sum.inl a)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_le_hyp_6862)
    have hX := card_sum_le_lem_86 hb
    have h := abs_le_lem_2080 h_finrank_le_hyp_120 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_log_abs_le_hyp_2
      h_diff_hyp hlh (a := Fintype.card 𝒞.θ * |C₀|) (by linarith) h_finrank_le_hyp_168 h_log_sum_mem_hyp_16
    rw [h_step_hyp_9172]
    exact h
  have h_log_height_hyp_4 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ ConvexMeasureGenNs * Λ := by
    rw [log_height_finrank_eq_lem_74]
    exact h_mem_hyp_2646
  have h_log_height_hyp_2 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ LinearRecurrenceNatNs8 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.mvpolyPolyIdealDef v * D.core_arithmetic_nonempty_lem t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.wittPolyDef, CoreArithmeticNs3828.core_arithmetic_nonempty_lem, Cone.mvpolyPolyIdealDef, mul_pow, mul_assoc]
    have hw : (𝒞.mvpolyPolyIdealDef v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
      rcases v with a | j
      · simpa [Cone.mvpolyPolyIdealDef] using h_sum_le_hyp_14
      · simpa [Cone.mvpolyPolyIdealDef] using h_step_hyp_21674 j
    have h1 := log_height_le_lem_86 (algebraMap L L' l ^ 𝒞.mvpolyPolyIdealDef v) (D.core_arithmetic_nonempty_lem t y v)
    rw [log_height_eq_lem_42] at h1
    have h2 := (div_le_iff₀ h_finrank_le_hyp_136).mp (matrix_linear_exists_lem_288 v)
    have PolynomialRingsNs1186 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_finrank_le_hyp_136).mp h_log_height_hyp_4)
      (Nat.cast_nonneg (𝒞.mvpolyPolyIdealDef v))
    have MatrixLinearNs1124 := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg h_le_hyp_6408 h_le_hyp_6862) h_finrank_le_hyp_136.le)
    have PolynomialRingsNs2176 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) h_le_hyp_6862)
      h_finrank_le_hyp_136.le
    rw [e, div_le_iff₀ h_finrank_le_hyp_136, h_mvpoly_poly_ne_zero_hyp_6]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ CoreArithmeticNs1612 * Λ := fun f => by
    have h := h_mem_hyp_3230 f L' x
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (LinearRecurrenceNatNs8 * Λ) * finrank ℚ L' := by
      have := card_sum_le_lem_86 (d := (finrank ℚ L' : ℝ)) h_log_height_hyp_2
      rwa [div_le_iff₀ h_finrank_le_hyp_136] at this
    have CoreArithmeticNs3954 : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * (LinearRecurrenceNatNs8 * Λ) * finrank ℚ L') :=
      mul_le_mul (hN f) hs (Finset.sum_nonneg fun v _ => logHeight_nonneg _) val_fld_4070
    have G2 : (finrank ℚ L' : ℝ) * IsExpNormExistsPred16 f ≤ finrank ℚ L' * ((∑ f, IsExpNormExistsPred16 f) * Λ) :=
      mul_le_mul_of_nonneg_left ((h_sum_le_hyp_110 f).trans (le_mul_of_one_le_right h_sum_le_hyp_92 h_le_hyp_7142)) h_finrank_le_hyp_136.le
    rw [div_le_iff₀ h_finrank_le_hyp_136, h_le_hyp_8244]
    linarith
  have h_log_height_hyp_40 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ LinearRecurrenceNs138 * Λ := by
    have hX := card_sum_le_lem_86 hW
    have h := abs_le_lem_2080 h_finrank_le_hyp_136 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_abs_le_hyp_10
      h_diff_hyp h_le_hyp_13238 (a := Fintype.card 𝒞.Φ * CoreArithmeticNs1612) (by linarith) h_log_abs_hyp_4 h_log_sum_mem_hyp_16
    rw [hCs]
    exact h
  have h_log_height_hyp_6 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (LinearRecurrenceNs138 + CoreArithmeticNs1612) * Λ := fun f => by
    have h1 := log_height_le_lem_86 σ (aeval x (𝒞.W f))
    have h2 := h_log_height_hyp_40
    have h3 := hW f
    rw [div_le_iff₀ h_finrank_le_hyp_136] at h2 h3 ⊢
    linarith
  have h_step_hyp_146 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := card_sum_le_lem_86 h_log_height_hyp_6
    have h := abs_le_lem_2080 h_finrank_le_hyp_136 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_abs_le_hyp_10
      h_diff_hyp (h_step_hyp_20170 f) (a := Fintype.card 𝒞.Φ * (LinearRecurrenceNs138 + CoreArithmeticNs1612)) (by linarith) h_log_abs_hyp_4 h_log_sum_mem_hyp_16
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ h_step_hyp_36252 + ConvexMeasureGenNs + LinearRecurrenceNatNs8 + LinearRecurrenceNs138 + CA → c * Λ ≤ (h_step_hyp_36252 + ConvexMeasureGenNs + LinearRecurrenceNatNs8 + LinearRecurrenceNs138 + CA) * Λ :=
    fun hc => mul_le_mul_of_nonneg_right hc h_le_hyp_6862
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_step_hyp_51298, h_step_hyp_26250, mul_ne_zero h_ne_zero_hyp_608 hDs, inv_ne_zero h_le_hyp_11494, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_step_hyp_25792 _ (h_step_hyp_9802 q hq)⟩, ⟨θ', rfl, fun q hq => h_step_hyp_44858 _ (h_step_hyp_9802 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_sum_hyp_230, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => val_le_of_prime_spectrum_lem_26 w ((hsS a).algebraMap), ?_⟩
    exact val_exists_of_prime_spectrum_ideal_lem (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_step_hyp_40318 _ (h_step_hyp_9802 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact val_le_of_prime_spectrum_lem_26 w ((h_finrank_le_hyp_28 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (h_step_hyp_9802 q hq) w hw
  · intro w hw
    have h_step_hyp_12938 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : CoreArithmeticNs3828 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, CoreArithmeticNs3828.omega, CoreArithmeticNs3828.core_arithmetic_nonempty_lem, div_inv_eq_mul, mul_comm]
    simp only [h_step_hyp_12938]
    exact ⟨fun f => val_le_of_prime_spectrum_lem_26 w (h_step_hyp_63012 f), h_step_hyp_36264 _ (h_step_hyp_9802 q hq) w hw⟩
  · have h := abs_le_lem_2080 h_finrank_le_hyp_136 le_rfl h_log_abs_le_hyp_10 h_diff_hyp (X := 0) (C := CombinatoricsGraphNs366) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ CombinatoricsGraphNs366 * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_step_hyp_34476)
      (by simp) h_log_abs_hyp_4 h_log_sum_mem_hyp_16
    rw [← h_step_hyp_3598] at h
    exact h.trans (hle (by linarith))
  · have h := abs_le_lem_2080 h_finrank_le_hyp_120 le_rfl h_log_abs_le_hyp_2 h_diff_hyp (X := 0) (C := CombinatoricsGraphNs366) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ CombinatoricsGraphNs366 * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_log_height_hyp_22)
      (by simp) h_finrank_le_hyp_168 h_log_sum_mem_hyp_16
    rw [← h_step_hyp_3598] at h
    exact h.trans (hle (by linarith))
  · show logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_mem_hyp_2646.trans (hle (by linarith))
  · exact fun v => (h_log_height_hyp_2 v).trans (hle (by linarith))
  · show logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [log_height_eq_lem_44]
    exact h_log_height_hyp_40.trans (hle (by linarith))
  · exact fun f => (h_step_hyp_146 f).trans (hle (by linarith))

end Arithmetic2.AbelianHeights
