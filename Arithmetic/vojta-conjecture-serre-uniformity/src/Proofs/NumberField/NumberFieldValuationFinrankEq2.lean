module
public import Proofs.Galois.GaloisNumberFieldValuation5
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

open AuxNs3019 aux_sym_4157 Real NumberField IsDedekindDomain Module
open scoped Classical

namespace AuxNs3512.F
noncomputable section

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem ideal_log_eq_lem_5 {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) : ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    (multiplicity w.asIdeal I : ℝ) * log (Ideal.absNorm w.asIdeal) = log (Ideal.absNorm I) := by
  have hf := ne_zero_of_ideal_lem_6 hI
  have h2 := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw] at h2
  have h3 := congrArg (fun J => log (Ideal.absNorm J : ℕ)) h2
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at h3
  rw [log_prod fun w _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))] at h3
  simp only [log_pow] at h3
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw, h3]

theorem aux_eq_lem_1271 (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 L)}) = n ^ finrank ℚ L := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem aux_le_lem_5102 : 1 ≤ aux_sym_8790 w := by
  have n : w.valuation L (aux_sym_267 w : L) ≠ 0 := by simp [(prime_lem_30 w).ne_zero]
  have h := aux_lt_lem_498 w
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [aux_sym_8790, aux_sym_7900]
  change 1 ≤ -WithZero.log (w.valuation L (aux_sym_267 w : L))
  omega

theorem finrank_le_lem_40 : aux_sym_8790 w ≤ finrank ℚ L := by
  rw [ideal_eq_lem_44, Nat.cast_le, ← Nat.pow_dvd_pow_iff_le_right (prime_lem_30 w).one_lt, ← aux_eq_lem_1271]
  refine (pow_dvd_pow_of_dvd ((aux_lem_297 w _).1 (Ideal.absNorm_mem _)) _).trans ?_
  rw [← map_pow]
  exact map_dvd _ (pow_multiplicity_dvd _ _)

theorem log_eq_zero_of_prime_lem {l : ℕ} (hl : l.Prime) :
    aux_decl_264 (fun w : HeightOneSpectrum (𝓞 L) => if aux_sym_7900 w (l : L) = 0 then 0 else aux_sym_8790 w) = log l := by
  have aux_sym_7933 : (l : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have d : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h := ideal_log_eq_lem_5 (Ideal.span_singleton_eq_bot.not.2 aux_sym_7933)
  rw [aux_eq_lem_1271, Nat.cast_pow, log_pow] at h
  rw [aux_decl_264, div_eq_iff d, mul_comm (log l), ← h]
  refine finsum_congr fun w => ?_
  congr 1
  have e := aux_eq_lem_7340 w aux_sym_7933
  rw [map_natCast] at e
  split_ifs with c
  · exact_mod_cast c.symm.trans e
  · have : aux_sym_267 w = l := by
      refine (Nat.prime_dvd_prime_iff_eq (prime_lem_30 w) hl).1 ((aux_lem_297 w l).1 ?_)
      by_contra n
      have := aux_lem_65 w n
      rw [map_natCast] at this
      simp [aux_sym_7900, this] at c
    rw [ideal_eq_lem_44, this]
    simp

variable {K : Type} [Field K] [NumberField K] [Algebra K L]

theorem aux_eq_lem_11058 {u : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K)} (hu : ∀ w, algHomComapDef_4 w (u w))
    {g : HeightOneSpectrum (𝓞 K) → ℝ} (hg : g.support.Finite) :
    aux_decl_264 (fun w => auxDef_3039 (F := K) w * g (u w)) = aux_decl_264 g := by
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  have iff (w v) : algHomComapDef_4 w v ↔ u w = v :=
    ⟨fun h => HeightOneSpectrum.ext ((hu w).symm.trans h), fun h => h ▸ hu w⟩
  have h (v : HeightOneSpectrum (𝓞 K)) := finrank_ideal_mem_lem_3 (L := L) {v} (Set.finite_singleton v)
  simp only [Set.mem_singleton_iff, exists_eq_left, finsum_eq_if, iff] at h
  have e (w) : auxDef_3039 (F := K) w * g (u w) * log (Ideal.absNorm w.asIdeal) = ∑ v ∈ hg.toFinset,
      g v * if u w = v then (auxDef_3039 (F := K) w : ℝ) * log (Ideal.absNorm w.asIdeal) else 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs with c
    · ring
    · have : g (u w) = 0 := by simpa using c
      simp [this]
  rw [aux_decl_264, aux_decl_264, finsum_congr e, finsum_sum_comm, finsum_eq_sum_of_support_subset _ (s := hg.toFinset)
    (by simpa using Function.support_mul_subset_left _ _), Finset.sum_div, Finset.sum_div]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_finsum, mul_div_assoc, h, finsum_eq_single _ v fun x hx => if_neg hx, if_pos rfl, mul_div_assoc]
  · intro v _
    refine (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) ?_).subset fun w hw => ?_
    · exact (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.2 v.ne_bot
    · have : u w = v := by
        by_contra c
        simp [c] at hw
      exact (alg_hom_iff_of_ideal_lem_2 w K _).2 (dvd_of_eq ((iff w v).2 this))

theorem alg_hom_eq_lem_306 (p : ℕ) (j : K) : aux_sym_5331 p (algebraMap K L j) = aux_sym_5331 p j := by
  have hu : ∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 K), algHomComapDef_4 w v := fun w =>
    have := w.isPrime
    ⟨⟨w.asIdeal.comap (algebraMap _ _), inferInstance, mt Ideal.eq_bot_of_under_eq_bot w.ne_bot⟩, rfl⟩
  choose u hu using hu
  rw [aux_sym_5331, aux_sym_5331, ← aux_eq_lem_11058 hu]
  · congr 1
    funext w
    have o := alg_hom_eq_lem_345 (hu w)
    have r : aux_sym_267 w = aux_sym_267 (u w) := by
      refine (Nat.prime_dvd_prime_iff_eq (prime_lem_30 w) (prime_lem_30 _)).1 ((aux_lem_297 w _).1 ?_)
      have := (aux_lem_297 (u w) _).2 dvd_rfl
      rwa [← hu w, Ideal.mem_comap, map_natCast] at this
    have e : aux_sym_8790 w = auxDef_3039 (F := K) w * aux_sym_8790 (u w) := by
      rw [aux_sym_8790, aux_sym_8790, ← o, map_natCast]
      exact congrArg (fun n : ℕ => aux_sym_7900 w (n : L)) r
    have e0 : (0 : ℤ) < auxDef_3039 (F := K) w := by
      refine (Nat.cast_nonneg _).lt_of_ne fun h => ?_
      have := aux_le_lem_5102 w
      rw [e, ← h] at this
      simp at this
    have a : (6 * p : L) = algebraMap K L (6 * p) := by simp [map_ofNat]
    rw [a, o, o, e, mul_ite, mul_zero]
    push_cast
    refine if_congr (and_congr ⟨fun h => ?_, fun h => ?_⟩ (mul_eq_zero_iff_left e0.ne')) rfl rfl <;> nlinarith
  · refine (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun v aux_sym_6589 => ?_
    have h : aux_sym_7900 v j < 0 := by
      by_contra c
      simp [c] at aux_sym_6589
    have n : v.valuation K j ≠ 0 := fun n ↦ by simp [aux_sym_7900, n] at h
    change 1 < v.valuation K j
    rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    simpa [aux_sym_7900] using h

theorem aux_lem_16876 (ι : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1) := by
  let V := (w.valuation L).valuationSubring
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp V.subtype)
  have a (x) : ι x ∈ O ↔ w.valuation L x ≤ 1 := by
    refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
    rcases V.mem_or_inv_mem x with m | m
    · exact m
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    obtain ⟨y, hy⟩ := (loc.map_nonunit ⟨_, m⟩ (IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by
      simp [x0])))).exists_right_inv
    have : x⁻¹ * y = 1 := congrArg Subtype.val hy
    rw [(inv_mul_eq_one₀ x0).1 this]
    exact y.2
  have e : (O.valuation.comap ι).IsEquiv (w.valuation L) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (a x)
  exact ⟨O, fun x => ⟨a x, O.mem_nonunits_iff.trans e.lt_one_iff_lt_one⟩⟩

theorem aux_sym_7837 : AuxNs6595 := fun _ _ _ => ⟨fun w => ⟨aux_le_lem_5102 w, finrank_le_lem_40 w⟩, fun _ => log_eq_zero_of_prime_lem,
  fun _ _ _ f p j => letI := f.toAlgebra; alg_hom_eq_lem_306 p j, fun ι w => aux_lem_16876 w ι⟩

end
end AuxNs3512.F
