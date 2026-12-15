import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum
import Proofs.WittSubspace.FAuxFinPlaceIdeal

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs128
variable {F : Type} [Field F] [NumberField F]

theorem fin_place_log_le_lem (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ mass_2 v := Real.log_natCast_nonneg _

theorem poly_ideal_iff_lem (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (n : ℕ) :
    z ∈ v.asIdeal ^ n ↔ n ≤ nat_deg_exists_lem v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, nat_deg_exists_lem]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem witt_subspace_le_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (nat_deg_exists_lem v x) (nat_deg_exists_lem v y) ≤ nat_deg_exists_lem v (x + y) := by
  rw [← poly_ideal_iff_lem v hxy]
  exact Ideal.add_mem _ ((poly_ideal_iff_lem v hx _).2 (min_le_left _ _)) ((poly_ideal_iff_lem v hy _).2 (min_le_right _ _))

theorem artin_galois_eq_lem_102 (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : nat_deg_exists_lem v (-z) = nat_deg_exists_lem v z := by
  unfold nat_deg_exists_lem
  rw [Ideal.span_singleton_neg]

theorem ideal_norm_ideal_mem_of_prime_spectrum_lem_12 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → v ∈ S) :
    ∑ v ∈ S, (multiplicity v.asIdeal I : ℝ) * mass_2 v = Real.log (Ideal.absNorm I) := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆
      (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v core_arithmetic_eq_lem_15176
    apply hS
    by_contra h
    apply core_arithmetic_eq_lem_15176
    have h0 : multiplicity v.asIdeal I = 0 := by
      by_contra h0
      exact h (dvd_trans (dvd_pow_self _ h0) (pow_multiplicity_dvd _ _))
    simp only [h0, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfac
  have hN : (Ideal.absNorm I : ℝ) = ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I := by
    calc (Ideal.absNorm I : ℝ) = (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I) : ℝ) := by
          rw [hfac]
      _ = _ := by rw [map_prod, Nat.cast_prod]; simp only [map_pow, Nat.cast_pow]
  have coeff_ne_zero_of_val_lem : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v h =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  rw [hN, Real.log_prod (fun v _ => pow_ne_zero _ (coeff_ne_zero_of_val_lem v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.log_pow, mass_2]

theorem log_abs_mem_of_prime_spectrum_ideal_lem {z : 𝓞 F} (hz : z ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ S) :
    ∑ v ∈ S, (nat_deg_exists_lem v z : ℝ) * mass_2 v = Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h := ideal_norm_ideal_mem_of_prime_spectrum_lem_12 hs S (fun v core_arithmetic_eq_lem_15176 => hS v (Ideal.dvd_span_singleton.mp core_arithmetic_eq_lem_15176))
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

theorem inf_place_log_prop_of_abs_lem {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem inf_place_le_lem (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem inf_place_sum_le_lem (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem witt_subspace_le_of_inf_place_abs_lem {X Y Z M θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (IsConvexMeasureExistsPred82 : 0 < Z) (h_le_hyp_512 : Z ≤ X + Y)
    (h_le_hyp_13542 : Y ≤ Z + X) (h_le_hyp_8708 : X ≤ Z + Y) (h_log_le_hyp_912 : Real.log X ≤ θ) (h_log_le_hyp_128 : Real.log Y ≤ θ)
    (h_step_hyp_16348 : Real.log Z ≤ θ) (hM : M = X ∨ M = Y ∨ M = Z) (val_fld_5182 : M ≤ X) (h_le_hyp_13354 : M ≤ Y) (h_le_hyp_7514 : M ≤ Z)
    (IsSumExistsPred28 : θ - 3 ≤ Real.log (max X Y)) :
    θ - 4 ≤ Real.log (max X Z) ∧
    3 * Real.log (max X Z) - 8 ≤ Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ∧
    Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ≤ 3 * θ := by
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl : ∀ {U V : ℝ}, 0 < U → 0 < V → U ≤ 2 * V → Real.log U ≤ Real.log 2 + Real.log V := by
    intro U V hU hV h
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hU h
  have h_lt_hyp_1570 : 0 < max X Z := lt_max_of_lt_left hX
  have h_lt_hyp_666 : 0 < max X Y := lt_max_of_lt_left hX
  refine ⟨?_, ?_, ?_⟩
  · have hle : max X Y ≤ 2 * max X Z :=
      max_le (by linarith [le_max_left X Z]) (by linarith [le_max_left X Z, le_max_right X Z])
    have := hl h_lt_hyp_666 h_lt_hyp_1570 hle
    linarith
  · rcases hM with rfl | rfl | rfl
    · have hZ2 : Z ≤ 2 * Y := by linarith
      have := hl IsConvexMeasureExistsPred82 hY hZ2
      rw [max_eq_right h_le_hyp_7514]
      linarith
    · have hX2 : X ≤ 2 * Z := by linarith
      have hZ2 : Z ≤ 2 * X := by linarith
      have h1 := hl hX IsConvexMeasureExistsPred82 hX2
      have h3 := hl IsConvexMeasureExistsPred82 hX hZ2
      rcases le_total X Z with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have hX2 : X ≤ 2 * Y := by linarith
      have := hl hX hY hX2
      rw [max_eq_left val_fld_5182]
      linarith
  · rcases hM with rfl | rfl | rfl <;> linarith

theorem witt_subspace_eq_zero_lem_150 {A B C o p m : ℕ} (k : Fin 3) (ho : ![A, B, C] k = o) (hp : ![B, A, A] k = p)
    (hA : A ≤ o) (hB : B ≤ o) (hC : C ≤ o) (he : o = p + m) (u1 : min A B ≤ C) (core_arithmetic_eq_lem_20322 : min C A ≤ B)
    (wittMvpolyPolyDef_84 : min C B ≤ A) :
    A + B + C ≤ m + 3 * min A C ∧ min A C ≤ p ∧ (A = C → B = C → m = 0) := by
  fin_cases k <;> simp at ho hp <;> omega

theorem witt_subspace_eq_of_prime_spectrum_lem_10 (v : HeightOneSpectrum (𝓞 F)) (a b c : 𝓞 F) (k : Fin 3) :
    nat_deg_exists_lem v (![a, b, c] k) = ![nat_deg_exists_lem v a, nat_deg_exists_lem v b, nat_deg_exists_lem v c] k := by
  fin_cases k <;> rfl

theorem witt_subspace_eq_of_inf_place_lem_48 (w : InfinitePlace F) (a b c : 𝓞 F) (k : Fin 3) :
    w ((![a, b, c] k : 𝓞 F) : F) = ![w (a : F), w (b : F), w (c : F)] k := by
  fin_cases k <;> rfl

theorem witt_subspace_lt_lem_96 (X Y Z : ℝ) (k : Fin 3) : ![X, Y, Z] k = X ∨ ![X, Y, Z] k = Y ∨ ![X, Y, Z] k = Z := by
  fin_cases k <;> simp

end WittSubspaceNs128

open WittSubspaceNs128 in
theorem witt_subspace_eq_lem_2176 : WittSubspaceNs128 := by
  intro F _ _ x θ a b S j m j' hB hS hj hj'
  dsimp only
  obtain ⟨hxe, coeff_ne_zero_of_val_lem⟩ := hB.eq
  have ha : a ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp [h])
  have hb : b ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp [h])
  have hc : a + b ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp [h])
  have hcF : ((a + b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hc
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hx : x = (a : F) / ((a + b : 𝓞 F) : F) := eq_div_of_mul_eq hcF hxe
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have h_lt_hyp_842 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have h_sum_hyp_320 : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have h_nat_deg_hyp_62 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hSc : ∀ v : HeightOneSpectrum (𝓞 F), a + b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_left _ _ h)
  have h_step_hyp_62530 := log_abs_mem_of_prime_spectrum_ideal_lem ha S h_sum_hyp_320
  rw [inf_place_log_prop_of_abs_lem ha] at h_step_hyp_62530
  have h_le_hyp_4398 := log_abs_mem_of_prime_spectrum_ideal_lem hb S h_nat_deg_hyp_62
  rw [inf_place_log_prop_of_abs_lem hb] at h_le_hyp_4398
  have h_le_hyp_4490 := log_abs_mem_of_prime_spectrum_ideal_lem hc S hSc
  rw [inf_place_log_prop_of_abs_lem hc] at h_le_hyp_4490
  have h_eq_hyp_9092 := log_abs_mem_of_prime_spectrum_ideal_lem coeff_ne_zero_of_val_lem S (fun v h => (hS v).2 h)
  rw [inf_place_log_prop_of_abs_lem coeff_ne_zero_of_val_lem] at h_eq_hyp_9092
  have hpa : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => w.pos_iff.mpr haF
  have hpb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => w.pos_iff.mpr hbF
  have hpc : ∀ w : InfinitePlace F, 0 < w ((a + b : 𝓞 F) : F) := fun w => w.pos_iff.mpr hcF
  have h_sum_mem_hyp : ∑ v ∈ S, (nat_deg_exists_lem v (a * b * (a + b)) : ℝ) * mass_2 v =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) := by
    rw [h_eq_hyp_9092, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : ((a * b * (a + b) : 𝓞 F) : F) = (a : F) * (b : F) * ((a + b : 𝓞 F) : F) := by push_cast; ring
    rw [e, map_mul, map_mul, Real.log_mul (mul_pos (hpa w) (hpb w)).ne' (hpc w).ne',
      Real.log_mul (hpa w).ne' (hpb w).ne']
    ring
  have h_step_hyp_23480 := Arithmetic2.F.finrank_lt_lem_66 F a (a + b) hc
  unfold Arithmetic2.F.logNorm at h_step_hyp_23480
  rw [inf_place_log_prop_of_abs_lem hc] at h_step_hyp_23480
  have hmax : ∀ w : InfinitePlace F, Real.log (w ((a + b : 𝓞 F) : F)) +
      Real.log (max 1 (w ((a : F) / ((a + b : 𝓞 F) : F)))) =
      Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    intro w
    have e : max 1 (w ((a : F) / ((a + b : 𝓞 F) : F))) =
        max (w (a : F)) (w ((a + b : 𝓞 F) : F)) / w ((a + b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpc w).le, div_self (hpc w).ne', max_comm]
    rw [e, Real.log_div (lt_max_of_lt_left (hpa w)).ne' (hpc w).ne']
    ring
  have h_eq_hyp_9294 : d * AbcStatement.ht ((a : F) / ((a + b : 𝓞 F) : F)) + Real.log (Ideal.absNorm (Ideal.span {a, a + b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [h_step_hyp_23480, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_add, hmax w]
  have h_mem_hyp_2074 : Ideal.span {a, a + b} ≠ ⊥ := by
    intro h
    have hm : a + b ∈ Ideal.span {a, a + b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hc hm
  have hG := ideal_norm_ideal_mem_of_prime_spectrum_lem_12 h_mem_hyp_2074 S
    (fun v core_arithmetic_eq_lem_15176 => hSc v ((Ideal.dvd_iff_le.mp core_arithmetic_eq_lem_15176) (Ideal.subset_span (by simp))))
  have h_step_hyp_6248 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {a, a + b}) = min (nat_deg_exists_lem v a) (nat_deg_exists_lem v (a + b)) := by
    intro v
    have h1 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h2 : Ideal.span {a + b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h2]
    rfl
  simp only [h_step_hyp_6248] at hG
  have h_eq_hyp_322 : ∀ v ∈ S, (nat_deg_exists_lem v a + nat_deg_exists_lem v b + nat_deg_exists_lem v (a + b) ≤ m v + 3 * min (nat_deg_exists_lem v a) (nat_deg_exists_lem v (a + b))) ∧
      min (nat_deg_exists_lem v a) (nat_deg_exists_lem v (a + b)) ≤ nat_deg_exists_lem v (![b, a, a] (j v)) ∧
      (nat_deg_exists_lem v a = nat_deg_exists_lem v (a + b) → nat_deg_exists_lem v b = nat_deg_exists_lem v (a + b) → m v = 0) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h1, h2⟩ := hj v core_arithmetic_eq_lem_15176
    have u1 := witt_subspace_le_of_prime_spectrum_lem_2 v ha hb hc
    have core_arithmetic_eq_lem_20322 : min (nat_deg_exists_lem v (a + b)) (nat_deg_exists_lem v a) ≤ nat_deg_exists_lem v b := by
      have h := witt_subspace_le_of_prime_spectrum_lem_2 v hc (neg_ne_zero.mpr ha) (by rw [show a + b + -a = b by ring]; exact hb)
      rwa [artin_galois_eq_lem_102, show a + b + -a = b by ring] at h
    have wittMvpolyPolyDef_84 : min (nat_deg_exists_lem v (a + b)) (nat_deg_exists_lem v b) ≤ nat_deg_exists_lem v a := by
      have h := witt_subspace_le_of_prime_spectrum_lem_2 v hc (neg_ne_zero.mpr hb) (by rw [show a + b + -b = a by ring]; exact ha)
      rwa [artin_galois_eq_lem_102, show a + b + -b = a by ring] at h
    exact witt_subspace_eq_zero_lem_150 (j v) (witt_subspace_eq_of_prime_spectrum_lem_10 v a b (a + b) (j v)).symm (witt_subspace_eq_of_prime_spectrum_lem_10 v b a a (j v)).symm
      (h1 0) (h1 1) (h1 2) h2 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  have h_step_hyp_14294 : ∀ w : InfinitePlace F,
      θ - 4 ≤ Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) ∧
      3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8 ≤
        Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ∧
      Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ 3 * θ := by
    intro w
    have h_le_hyp_512 : w ((a + b : 𝓞 F) : F) ≤ w (a : F) + w (b : F) := by
      push_cast; exact inf_place_le_lem w _ _
    have h_le_hyp_13542 : w (b : F) ≤ w ((a + b : 𝓞 F) : F) + w (a : F) := by
      have h := inf_place_sum_le_lem w ((a + b : 𝓞 F) : F) (a : F)
      rwa [show ((a + b : 𝓞 F) : F) - (a : F) = (b : F) by push_cast; ring] at h
    have h_le_hyp_8708 : w (a : F) ≤ w ((a + b : 𝓞 F) : F) + w (b : F) := by
      have h := inf_place_sum_le_lem w ((a + b : 𝓞 F) : F) (b : F)
      rwa [show ((a + b : 𝓞 F) : F) - (b : F) = (a : F) by push_cast; ring] at h
    have hθ : ∀ z : 𝓞 F, 0 < w (z : F) → logHeightFinrankDef_2 z ≤ θ → Real.log (w (z : F)) ≤ θ := fun z hz hl =>
      (Real.log_le_log hz ((inf_place_le_lem_24 w _).trans (le_max_right 1 _))).trans hl
    have hM : w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (a : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (b : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w ((a + b : 𝓞 F) : F) := by
      rw [witt_subspace_eq_of_inf_place_lem_48]; exact witt_subspace_lt_lem_96 _ _ _ _
    have IsSumExistsPred28 : θ - 3 ≤ Real.log (max (w (a : F)) (w (b : F))) := by
      have h := Real.log_le_log (Real.exp_pos _) (hB.ge w)
      rwa [Real.log_exp] at h
    exact witt_subspace_le_of_inf_place_abs_lem (hpa w) (hpb w) (hpc w) h_le_hyp_512 h_le_hyp_13542 h_le_hyp_8708 (hθ a (hpa w) hB.le.1)
      (hθ b (hpb w) hB.le.2.1) (hθ (a + b) (hpc w) hB.le.2.2.1) hM (hj' w 0) (hj' w 1) (hj' w 2) IsSumExistsPred28
  have IsCoreArithmeticLePred400 : d * (θ - 4) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_step_hyp_14294 w).1 (hmn w)
  have polynomialRingsDef_1182 : 3 * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) -
      d * 8 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (h_step_hyp_14294 w).2.1 (hmn w)
    calc _ = (w.mult : ℝ) * (3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have coreArithmeticDef_2008 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤
      d * (3 * θ) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (h_step_hyp_14294 w).2.2 (hmn w)
    calc _ = (w.mult : ℝ) * (Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
          (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F)))) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have K1 : ∑ v ∈ S, ((min (nat_deg_exists_lem v a) (nat_deg_exists_lem v (a + b)) : ℕ) : ℝ) * mass_2 v ≤
      ∑ v ∈ S, (nat_deg_exists_lem v (![b, a, a] (j v)) : ℝ) * mass_2 v := by
    refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => mul_le_mul_of_nonneg_right ?_ (fin_place_log_le_lem v)
    exact_mod_cast (h_eq_hyp_322 v core_arithmetic_eq_lem_15176).2.1
  have K2 : ∑ v ∈ S, (nat_deg_exists_lem v a : ℝ) * mass_2 v + ∑ v ∈ S, (nat_deg_exists_lem v b : ℝ) * mass_2 v +
      ∑ v ∈ S, (nat_deg_exists_lem v (a + b) : ℝ) * mass_2 v ≤
      ∑ v ∈ S, (m v : ℝ) * mass_2 v + 3 * ∑ v ∈ S, ((min (nat_deg_exists_lem v a) (nat_deg_exists_lem v (a + b)) : ℕ) : ℝ) * mass_2 v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
    have h : ((nat_deg_exists_lem v a + nat_deg_exists_lem v b + nat_deg_exists_lem v (a + b) : ℕ) : ℝ) ≤ ((m v + 3 * min (nat_deg_exists_lem v a) (nat_deg_exists_lem v (a + b)) : ℕ) : ℝ) := by
      exact_mod_cast (h_eq_hyp_322 v core_arithmetic_eq_lem_15176).1
    have h' := mul_le_mul_of_nonneg_right h (fin_place_log_le_lem v)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    calc _ = ((nat_deg_exists_lem v a : ℝ) + nat_deg_exists_lem v b + nat_deg_exists_lem v (a + b)) * mass_2 v := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [h_sum_mem_hyp]
    linarith
  ·
    have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) = v.intValuation a / v.intValuation (a + b) ∧
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) = v.intValuation b / v.intValuation (a + b) := by
      intro v
      have e : (a : F) / ((a + b : 𝓞 F) : F) - 1 = ((-b : 𝓞 F) : F) / ((a + b : 𝓞 F) : F) := by
        rw [div_sub_one hcF]
        congr 1
        push_cast
        ring
      rw [e, map_div₀, map_div₀]
      refine ⟨?_, ?_⟩ <;>
        simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
    have h_le_hyp_12420 : ∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ S := by
      intro v core_arithmetic_eq_lem_15176
      by_contra h_mem_hyp_2832
      have h := mt (hS v).2 h_mem_hyp_2832
      have h3 : a + b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
      have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
      have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
      rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
      obtain ⟨e1, e2⟩ := hvx v
      rw [e1, e2, h1, h2, h3, div_one] at core_arithmetic_eq_lem_15176
      simp at core_arithmetic_eq_lem_15176
    have hpos : ∀ v ∈ S, 1 ≤ m v → (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) := by
      intro v core_arithmetic_eq_lem_15176 hm
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨e1, e2⟩ := hvx v
      have h_exp_le_hyp_16 : v.intValuation (a + b) ≠ 0 := v.intValuation_ne_zero _ hc
      rw [e1, div_eq_one_iff_eq h_exp_le_hyp_16, v.intValuation_eq_exp_neg_multiplicity ha,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h1
      rw [e2, div_eq_one_iff_eq h_exp_le_hyp_16, v.intValuation_eq_exp_neg_multiplicity hb,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h2
      have := (h_eq_hyp_322 v core_arithmetic_eq_lem_15176).2.2 (by unfold nat_deg_exists_lem; omega) (by unfold nat_deg_exists_lem; omega)
      omega
    have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}.Finite :=
      S.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => h_le_hyp_12420 v core_arithmetic_eq_lem_15176
    have h_step_hyp_15220 : d * AbcStatement.logarithmicRadical ((a : F) / ((a + b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      unfold AbcStatement.logarithmicRadical
      rw [← hd, mul_comm, div_mul_cancel₀ _ h_lt_hyp_842.ne']
      rfl
    rw [h_step_hyp_15220, finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ v ∈ S, ((min (m v) 1 : ℕ) : ℝ) * mass_2 v ≤ ∑ v ∈ S.filter (fun v => 1 ≤ m v), mass_2 v := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [Nat.min_eq_right h]; simp
          · have h0 : m v = 0 := by omega
            simp [h0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => by
            rw [Finset.mem_filter] at core_arithmetic_eq_lem_15176
            rw [Set.Finite.mem_toFinset]
            exact hpos v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2) (fun v _ _ => fin_place_log_le_lem v)
  ·
    classical
    have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := by
      intro h
      have hN := NumberField.absNorm_differentIdeal F (𝓞 F)
      rw [h, Ideal.absNorm_bot] at hN
      exact NumberField.discr_ne_zero F (Int.natAbs_eq_zero.mp hN.symm)
    have hT := Ideal.finite_factors (I := differentIdeal ℤ (𝓞 F)) hD
    have h_sum_hyp_326 := ideal_norm_ideal_mem_of_prime_spectrum_lem_12 hD (S ∪ hT.toFinset)
      (fun v core_arithmetic_eq_lem_15176 => Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact core_arithmetic_eq_lem_15176))
    calc ∑ v ∈ S, (idealPrimeSpectrumDef v : ℝ) * mass_2 v ≤ ∑ v ∈ S ∪ hT.toFinset, (idealPrimeSpectrumDef v : ℝ) * mass_2 v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (fin_place_log_le_lem v))
      _ = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := h_sum_hyp_326
      _ = d * discrFinrankLogDef_4 F := by
          rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
          unfold discrFinrankLogDef_4
          rw [← hd, mul_comm, div_mul_cancel₀ _ h_lt_hyp_842.ne']

end Arithmetic2.Flat.CoreArithmeticNs6
