module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly37
import Proofs.NumberField.NumberFieldPlaceFinrankEq3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module

private lemma eq_of_number_field_lem_59 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma finrank_alg_hom_of_number_field_lem_3 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L'), algebraMap L L' x] / finrank ℚ L' =
      logHeight ![(1 : L), x] / finrank ℚ L := by
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have aux_sym_6589 : algebraMap L L' ∘ ![(1 : L), x] = ![(1 : L'), algebraMap L L' x] := by
    funext i
    fin_cases i <;> simp
  have h := aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5 (L' := L') ![(1 : L), x]
  rw [aux_sym_6589] at h
  have h_step_40507 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have he : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  rw [h, ← Module.finrank_mul_finrank ℚ L L']
  push_cast
  field_simp

private lemma le_of_number_field_lem_75 {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [eq_of_number_field_lem_59]
  exact logHeight₁_mul_le x y

private lemma eq_of_number_field_lem_51 {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [eq_of_number_field_lem_59]
  exact logHeight₁_pow x m

private lemma eq_of_number_field_lem_52 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [eq_of_number_field_lem_59]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma aux_le_lem_8665 (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

private lemma prod_le_lem_19 [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma coeff_aeval_le_of_mvpoly_lem_4 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (aux_le_lem_8665 v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma aeval_le_of_mvpoly_prod_lem {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine aux_sym_6589.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    aux_sym_6589.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section auxDef_12271

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma i_sup_lem_7 {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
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

private lemma le_of_i_sup_lem_5 {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (h_step_4221 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have aux_sym_4831 := i_sup_lem_7 hx
  have aux_sym_1963 := i_sup_lem_7 hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v aux_sym_6589 => Real.iSup_le (h_step_4221 v aux_sym_6589) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow aux_sym_4831]
    exact finprod_le_finprod₀ aux_sym_1963 (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (aux_sym_4831.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end auxDef_12271

private lemma option_sum_le_lem {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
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

private lemma number_field_mvpoly_le_lem_6 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [NumberField K] (x : σ → K),
      logHeight ![(1 : K), aeval x P] ≤
        finrank ℚ K * B + P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have h_step_37854 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨Real.log B, Real.log_nonneg hB1, fun K _ _ x => ?_⟩
  set X : Option σ → K := fun o => o.elim 1 x with hX
  have h_step_54353 : X ≠ 0 := fun h => one_ne_zero (congr_fun h none)
  set N := P.totalDegree
  have hM : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (X o) := fun v =>
    le_trans (by simp [X]) (Finite.le_ciSup (fun o => v (X o)) none)
  have hmono : ∀ v : AbsoluteValue K ℝ, ∀ d ∈ P.support,
      v (∏ i ∈ d.support, x i ^ d i) ≤ (⨆ o, v (X o)) ^ N := by
    intro v d hd
    have hM1 := hM v
    have hρ : ∀ i, v (x i) ≤ ⨆ o, v (X o) := fun i =>
      Finite.le_ciSup (fun o => v (X o)) (some i)
    refine (prod_le_lem_19 v hρ d).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hM1 ?_
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have h_step_4221 : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ B * (⨆ o, v (X o)) ^ N := by
    intro v _ j
    have hM1 := hM v
    have aux_sym_5406 : 1 ≤ (⨆ o, v (X o)) ^ N := one_le_pow₀ hM1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (coeff_aeval_le_of_mvpoly_lem_4 v P x (hmono v)).trans ?_
      gcongr
      linarith
  have hnon : ∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ (⨆ o, v (X o)) ^ N := by
    intro v aux_sym_6589 j
    have hM1 := hM v
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      exact one_le_pow₀ hM1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact aeval_le_of_mvpoly_prod_lem (AdmissibleAbsValues.isNonarchimedean v aux_sym_6589) P x
        (pow_nonneg (zero_le_one.trans hM1) _) (hmono v)
  have h := le_of_i_sup_lem_5 h_step_54353 ![(1 : K), aeval x P] N hB1 h_step_4221 hnon
  rw [totalWeight_eq_finrank] at h
  have hl : logHeight ![(1 : K), aeval x P] ≤ finrank ℚ K * Real.log B + N * logHeight X := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
    calc _ ≤ Real.log (B ^ finrank ℚ K * mulHeight X ^ N) := Real.log_le_log (mulHeight_pos _) h
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hX' := option_sum_le_lem x
  exact hl.trans (by gcongr)

private lemma aux_le_lem_4310 {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

private lemma alg_hom_eq_of_number_field_prime_lem {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {ι : Type} {q : ℕ} (hq : q.Prime) (u : ι → L)
    (hint : ∀ a, IsIntegral ℤ (u a))
    (hprim : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∃ a, w.valuation L (u a) = 1)
    (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 L')) (hw' : (q : 𝓞 L') ∈ w'.asIdeal) :
    ∃ a, w'.valuation L' (algebraMap L L' (u a)) = 1 := by
  let φ : 𝓞 L →+* 𝓞 L' := algebraMap (𝓞 L) (𝓞 L')
  have hcoe : ∀ r : 𝓞 L, algebraMap (𝓞 L') L' (φ r) = algebraMap L L' (algebraMap (𝓞 L) L r) :=
    fun r => rfl
  have aux_sym_2439 : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmem : (q : 𝓞 L) ∈ w'.asIdeal.comap φ := by
    rw [Ideal.mem_comap, map_natCast]
    exact hw'
  have := w'.isPrime
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.comap φ, inferInstance, fun h => aux_sym_2439 (by rw [h] at hmem; simpa using hmem)⟩
  obtain ⟨a, ha⟩ := hprim w hmem
  refine ⟨a, ?_⟩
  let r : 𝓞 L := ⟨u a, (mem_integralClosure_iff ℤ L).mpr (hint a)⟩
  have hr : u a = algebraMap (𝓞 L) L r := rfl
  rw [hr, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem] at ha
  rw [hr, ← hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ha

private lemma log_le_lem_384 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private lemma prime_log_mem_lem_3 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

private lemma aeval_eq_of_mvpoly_lem_222 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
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

private lemma alg_hom_aeval_lem_7 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.aux_sym_4097 s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.aux_sym_1161 t y) (𝒞.W f) := by
  have h : 𝒞.aux_sym_4097 s t y =
      fun v => algebraMap L L' s ^ 𝒞.aux_sym_257 v * 𝒞.aux_sym_1161 t y v := by
    funext v
    rcases v with a | j
    · simp [Cone.aux_sym_4097, Cone.aux_sym_1161, Cone.aux_sym_257, map_mul]
    · simp [Cone.aux_sym_4097, Cone.aux_sym_1161, Cone.aux_sym_257]
  rw [h]
  exact aeval_eq_of_mvpoly_lem_222 (𝒞.fld_2844 f) _ _

private lemma aux_le_lem_8904 {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (h_step_54353 : 0 ≤ X)
    (h_step_33655 : 0 ≤ Y) (h_step_1054 : 0 ≤ Z) (hh : h ≤ C * (X + Y + d * Z)) (hX : X / d ≤ a * Λ)
    (hY : Y / d ≤ E * Λ) (aux_sym_5944 : Z ≤ E * Λ) : h / d ≤ |C| * (a + 2 * E) * Λ := by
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

private lemma card_sum_le_lem_43 {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

theorem aux_lem_3954 : auxDef_11802 := by
  intro h_step_47247 h_step_30817 h_step_38422 h_step_27770 h_step_1399 𝒞 g d K C₀ a₀ α
  obtain ⟨c₀, aux_sym_3590, hc₀, h_step_47247⟩ := h_step_47247 d
  obtain ⟨h_step_3298, h_step_1672⟩ := h_step_30817 d 𝒞.θ
  obtain ⟨h_step_24853, h_step_53481⟩ := h_step_30817 d 𝒞.Φ
  obtain ⟨aux_sym_5273, hB⟩ := h_step_38422 d g 𝒞.Φ
  obtain ⟨_, h_step_8232⟩ := h_step_27770 𝒞
  obtain ⟨aux_sym_4261, hD⟩ := h_step_1399 𝒞 d
  choose aux_sym_7144 h_step_8370 h_step_41714 using fun f => number_field_mvpoly_le_lem_6 (𝒞.W f)
  obtain ⟨E, h_step_4308, h_step_8498, h_step_20001⟩ : ∃ E : ℝ, 0 ≤ E ∧ K + |aux_sym_4261| ≤ E ∧ C₀ + 1 ≤ E :=
    ⟨|K| + |aux_sym_4261| + |C₀| + 1, by positivity, by linarith [le_abs_self K, abs_nonneg C₀],
      by linarith [le_abs_self C₀, abs_nonneg K, abs_nonneg aux_sym_4261]⟩
  have h_step_19182 : ∀ j, (𝒞.wt j : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := fun j =>
    (Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have h_step_6603 : (1 : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hN : ∀ f, ((𝒞.W f).totalDegree : ℝ) ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := fun f =>
    Finset.single_le_sum (f := fun f => ((𝒞.W f).totalDegree : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ f)
  have aux_sym_6804 : 0 ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_step_42148 : ∀ f, aux_sym_7144 f ≤ ∑ f, aux_sym_7144 f := fun f =>
    Finset.single_le_sum (f := aux_sym_7144) (fun f _ => h_step_8370 f) (Finset.mem_univ f)
  have h_step_32589 : 0 ≤ ∑ f, aux_sym_7144 f := Finset.sum_nonneg fun f _ => h_step_8370 f
  obtain ⟨h_step_31972, h_step_3159, h_step_1249⟩ : ∃ h_step_31972 : ℝ, h_step_31972 = |aux_sym_3590| * (0 + 2 * E) ∧ 0 ≤ h_step_31972 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (by linarith)⟩
  obtain ⟨aux_sym_995, h_step_8071, h_step_23046⟩ : ∃ aux_sym_995 : ℝ, aux_sym_995 = |h_step_3298| * (Fintype.card 𝒞.θ * |C₀| + 2 * E) ∧ 0 ≤ aux_sym_995 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by linarith))⟩
  obtain ⟨aux_sym_7783, h_step_12434, h_step_14921⟩ : ∃ aux_sym_7783 : ℝ, aux_sym_7783 = (1 + ∑ j, (𝒞.wt j : ℝ)) * aux_sym_995 + |C₀| ∧ 0 ≤ aux_sym_7783 :=
    ⟨_, rfl, add_nonneg (mul_nonneg (by linarith) h_step_23046) (abs_nonneg _)⟩
  obtain ⟨aux_sym_4159, h_step_29593, h_step_45901⟩ : ∃ aux_sym_4159 : ℝ, aux_sym_4159 = ∑ f, aux_sym_7144 f +
      (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * aux_sym_7783) ∧ 0 ≤ aux_sym_4159 :=
    ⟨_, rfl, add_nonneg h_step_32589 (mul_nonneg aux_sym_6804 (mul_nonneg (Nat.cast_nonneg _) h_step_14921))⟩
  obtain ⟨aux_sym_8737, hCs, h_step_37019⟩ : ∃ aux_sym_8737 : ℝ, aux_sym_8737 = |h_step_24853| * (Fintype.card 𝒞.Φ * aux_sym_4159 + 2 * E) ∧ 0 ≤ aux_sym_8737 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_45901)
      (by linarith))⟩
  obtain ⟨CA, hCA, h_step_52507⟩ : ∃ CA : ℝ, CA = |aux_sym_5273| * (Fintype.card 𝒞.Φ * (aux_sym_8737 + aux_sym_4159) + 2 * E) ∧
      0 ≤ CA :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg h_step_37019 h_step_45901)) (by linarith))⟩
  refine ⟨c₀, h_step_31972 + aux_sym_995 + aux_sym_7783 + aux_sym_8737 + CA, hc₀, ?_⟩
  intro L L' _ _ _ _ _ t y D n S h_step_52168 hvalid _ aux_sym_2202 hSp _ h_step_53826
  obtain ⟨aux_sym_8921, hgen, hrel, -, aux_sym_9449, ⟨f₀, hf₀⟩, hdisc⟩ := h_step_52168
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, numberFieldFinrankDef_40 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at aux_sym_2202 h_step_53826 hdisc ⊢
  have h_step_25591 : 1 ≤ Λ := by linarith
  have h_step_24673 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_step_13698 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) aux_sym_8921
  have h_step_40507 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_47040 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_step_8383 := log_le_lem_384 L
  have h_step_34230 := log_le_lem_384 L'
  have h_step_54773 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg aux_sym_4261]) h_step_24673)
  have h_step_39188 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right h_step_20001 h_step_24673
    nlinarith
  have h_step_10319 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' aux_sym_8921 t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold numberFieldFinrankDef_40
      field_simp
    have h_step_30417 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have aux_sym_7719 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg h_step_40507.le h_step_24673
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_step_40507).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self aux_sym_4261) P
    have aux_sym_8971 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg aux_sym_4261) P) aux_sym_7719
    have aux_sym_705 := mul_le_mul_of_nonneg_right h_step_8498 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_step_47040, h_step_30417]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have h_step_21958 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact prime_log_mem_lem_3 S hSp
  have h_step_8629 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_step_1054 : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, h_step_23200, -, h_step_22798, h_step_10994⟩ := h_step_47247 L h_step_13698 S'
  obtain ⟨θ', h_step_45423, -, h_step_39604, h_step_30395⟩ := h_step_47247 L' aux_sym_8921 S'
  rw [h_step_21958] at h_step_10994 h_step_30395
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs aux_sym_9449) (congr_fun h a₀)
  obtain ⟨l, h_step_17229, h_step_55144, h_step_35590, hlh⟩ := h_step_1672 L h_step_13698 (fun a => D.s * t a) hu S'
  rw [h_step_21958] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_step_55144 a
  set x := 𝒞.aux_sym_4097 (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, alg_hom_aeval_lem_7, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero h_step_17229 hDs)))
  obtain ⟨σ, h_step_41279, h_step_55792, h_step_31985, h_step_47735⟩ := h_step_53481 L' aux_sym_8921 _ hWx S'
  rw [h_step_21958] at h_step_47735
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_step_41279] using this
  obtain ⟨A, h_step_37578, hAint, h_step_17840⟩ := hB L' aux_sym_8921 _ S' hω h_step_55792 h_step_31985
  rw [h_step_21958] at h_step_17840
  have h_step_34078 : logHeight ![(1 : L), l] / finrank ℚ L ≤ aux_sym_995 * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ |C₀| * Λ := fun a => by
      rw [← finrank_alg_hom_of_number_field_lem_3 (L' := L')]
      exact (aux_sym_2202 (Sum.inl a)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_step_24673)
    have hX := card_sum_le_lem_43 hb
    have h := aux_le_lem_8904 h_step_40507 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_step_8383
      h_step_1054 hlh (a := Fintype.card 𝒞.θ * |C₀|) (by linarith) h_step_54773 h_step_39188
    rw [h_step_8071]
    exact h
  have h_step_1789 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ aux_sym_995 * Λ := by
    rw [finrank_alg_hom_of_number_field_lem_3]
    exact h_step_34078
  have h_step_324 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ aux_sym_7783 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.aux_sym_257 v * D.aux_sym_296 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.aux_sym_4097, aux_sym_10522.aux_sym_296, Cone.aux_sym_257, mul_pow, mul_assoc]
    have hw : (𝒞.aux_sym_257 v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
      rcases v with a | j
      · simpa [Cone.aux_sym_257] using h_step_6603
      · simpa [Cone.aux_sym_257] using h_step_19182 j
    have h1 := le_of_number_field_lem_75 (algebraMap L L' l ^ 𝒞.aux_sym_257 v) (D.aux_sym_296 t y v)
    rw [eq_of_number_field_lem_51] at h1
    have h2 := (div_le_iff₀ h_step_47040).mp (aux_sym_2202 v)
    have aux_sym_5369 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_step_47040).mp h_step_1789)
      (Nat.cast_nonneg (𝒞.aux_sym_257 v))
    have aux_sym_4354 := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg h_step_23046 h_step_24673) h_step_47040.le)
    have aux_sym_10335 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) h_step_24673)
      h_step_47040.le
    rw [e, div_le_iff₀ h_step_47040, h_step_12434]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ aux_sym_4159 * Λ := fun f => by
    have h := h_step_41714 f L' x
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (aux_sym_7783 * Λ) * finrank ℚ L' := by
      have := card_sum_le_lem_43 (d := (finrank ℚ L' : ℝ)) h_step_324
      rwa [div_le_iff₀ h_step_47040] at this
    have aux_sym_10825 : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * (aux_sym_7783 * Λ) * finrank ℚ L') :=
      mul_le_mul (hN f) hs (Finset.sum_nonneg fun v _ => logHeight_nonneg _) aux_sym_6804
    have G2 : (finrank ℚ L' : ℝ) * aux_sym_7144 f ≤ finrank ℚ L' * ((∑ f, aux_sym_7144 f) * Λ) :=
      mul_le_mul_of_nonneg_left ((h_step_42148 f).trans (le_mul_of_one_le_right h_step_32589 h_step_25591)) h_step_47040.le
    rw [div_le_iff₀ h_step_47040, h_step_29593]
    linarith
  have h_step_23319 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ aux_sym_8737 * Λ := by
    have hX := card_sum_le_lem_43 hW
    have h := aux_le_lem_8904 h_step_47040 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_step_34230
      h_step_1054 h_step_47735 (a := Fintype.card 𝒞.Φ * aux_sym_4159) (by linarith) h_step_10319 h_step_39188
    rw [hCs]
    exact h
  have h_step_1926 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (aux_sym_8737 + aux_sym_4159) * Λ := fun f => by
    have h1 := le_of_number_field_lem_75 σ (aeval x (𝒞.W f))
    have h2 := h_step_23319
    have h3 := hW f
    rw [div_le_iff₀ h_step_47040] at h2 h3 ⊢
    linarith
  have h_step_109 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := card_sum_le_lem_43 h_step_1926
    have h := aux_le_lem_8904 h_step_47040 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_step_34230
      h_step_1054 (h_step_17840 f) (a := Fintype.card 𝒞.Φ * (aux_sym_8737 + aux_sym_4159)) (by linarith) h_step_10319 h_step_39188
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ h_step_31972 + aux_sym_995 + aux_sym_7783 + aux_sym_8737 + CA → c * Λ ≤ (h_step_31972 + aux_sym_995 + aux_sym_7783 + aux_sym_8737 + CA) * Λ :=
    fun hc => mul_le_mul_of_nonneg_right hc h_step_24673
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_step_45423, h_step_23200, mul_ne_zero h_step_17229 hDs, inv_ne_zero h_step_41279, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_step_22798 _ (h_step_8629 q hq)⟩, ⟨θ', rfl, fun q hq => h_step_39604 _ (h_step_8629 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_step_37578, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => aux_le_lem_4310 w ((hsS a).algebraMap), ?_⟩
    exact alg_hom_eq_of_number_field_prime_lem (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_step_35590 _ (h_step_8629 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact aux_le_lem_4310 w ((h_step_8232 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (h_step_8629 q hq) w hw
  · intro w hw
    have h_step_11417 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : aux_sym_10522 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, aux_sym_10522.omega, aux_sym_10522.aux_sym_296, div_inv_eq_mul, mul_comm]
    simp only [h_step_11417]
    exact ⟨fun f => aux_le_lem_4310 w (h_step_55792 f), h_step_31985 _ (h_step_8629 q hq) w hw⟩
  · have h := aux_le_lem_8904 h_step_47040 le_rfl h_step_34230 h_step_1054 (X := 0) (C := aux_sym_3590) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ aux_sym_3590 * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_step_30395)
      (by simp) h_step_10319 h_step_39188
    rw [← h_step_3159] at h
    exact h.trans (hle (by linarith))
  · have h := aux_le_lem_8904 h_step_40507 le_rfl h_step_8383 h_step_1054 (X := 0) (C := aux_sym_3590) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ aux_sym_3590 * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_step_10994)
      (by simp) h_step_54773 h_step_39188
    rw [← h_step_3159] at h
    exact h.trans (hle (by linarith))
  · show logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_step_34078.trans (hle (by linarith))
  · exact fun v => (h_step_324 v).trans (hle (by linarith))
  · show logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [eq_of_number_field_lem_52]
    exact h_step_23319.trans (hle (by linarith))
  · exact fun f => (h_step_109 f).trans (hle (by linarith))

end aux_sym_5167.aux_sym_6953
