import Mathlib.RepresentationTheory.Basic
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq11
import Proofs.Galois.GaloisIntermediateFieldNumberField26

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80} [NumberField K]

theorem aux_nonempty_lem_13 (w : aux_sym_9762 K) : Nonempty (AuxNs6421 w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, h_step_38512, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  let e : auxDef_6726 →+* PadicAlgCl p :=
    (IsAlgClosed.lift : auxDef_6726 →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 auxDef_6726) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K)
      (𝓞 auxDef_6726))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 auxDef_6726), R.IsPrime → (p : 𝓞 auxDef_6726) ∈ R → ∀ n : ℤ,
      (n : 𝓞 auxDef_6726) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 aux_sym_10106 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using aux_sym_10106))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 auxDef_6726) ∈ aux_sym_9762.idealNormDef e := by
    change ‖e ((p : 𝓞 auxDef_6726) : auxDef_6726)‖ < 1
    rw [show ((p : 𝓞 auxDef_6726) : auxDef_6726) = p from map_natCast
      (algebraMap (𝓞 auxDef_6726) auxDef_6726) p, map_natCast,
      AuxNs43.norm_iff_lem_4]
  have aux_sym_1112 : (p : 𝓞 auxDef_6726) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at h_step_38512
  obtain ⟨g, hg⟩ := alg_hom_iff_of_ideal_lem_3 ℚ (aux_sym_9762.idealNormDef e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime aux_sym_1112])
  exact ⟨⟨p, e.comp (g : auxDef_6726 →+* auxDef_6726), fun z => by
    rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem AuxNs6421.aux_iff_lem_1166 {w : aux_sym_9762 K} (E : AuxNs6421 w) (n : ℤ) :
    auxDef_12889 w n ↔ (E.p : ℤ) ∣ n := by
  rw [auxDef_12889, E.above, show (((n : 𝓞 K) : K) : auxDef_6726) = n from map_intCast
    (algebraMap (𝓞 K) auxDef_6726) n,
    map_intCast, aux_sym_9762.norm_eq_lem_130, Padic.norm_intCast_lt_one_iff]

theorem finrank_finset_iff_lem {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Finset (aux_sym_9762 K), (∀ w, w ∈ S ↔ auxDef_12889 w n) ∧
    ∏ w ∈ S, cardDef_50 w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : aux_sym_9762 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, auxDef_12889, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80} [NumberField K]

theorem norm_lt_lem_17 {c : auxDef_6726} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : aux_sym_9762 K | ∃ E : AuxNs6421 w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 auxDef_6726, (x : auxDef_6726) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := finrank_finset_iff_lem (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.aux_iff_lem_1166, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff,
    ← aux_sym_9762.norm_eq_lem_130,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 auxDef_6726) auxDef_6726),
      ← eq_intCast (algebraMap ℤ (𝓞 auxDef_6726)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE
    (aux_sym_9762.norm_le_lem_302 E.e d)

theorem aux_ne_lem_78 (z : auxDef_6726) :
    {w : aux_sym_9762 K | ∃ g, auxDef_13038 w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ auxDef_6726).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : auxDef_6726 | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite auxDef_6726).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    norm_lt_lem_17 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : auxDef_6726 →+* auxDef_6726).toIntAlgHom,
    ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (aux_sym_9762.norm_le_lem_277 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : auxDef_6726 →+* auxDef_6726).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem exists_of_subgroup_lem {N : Subgroup (auxDef_8156 K)} (ho : subgroupFinsetDef_11 N) :
    {w : aux_sym_9762 K | ∃ g, auxDef_13038 w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => aux_ne_lem_78 (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M']
  [Group Γ] {ρ : Representation R (auxDef_8156 K) M} {ρ' : Representation R (auxDef_8156 K) M'}
  {e : M →+ M' →+ Additive auxDef_6726ˣ} {i : Γ →* auxDef_8156 K}
variable [NumberField K] [Finite M] {w : aux_sym_9762 K} {E : AuxNs6421 w}

theorem exists_of_subgroup_lem_2 {N : Subgroup (auxDef_8156 K)} (ho : subgroupFinsetDef_11 N) :
    {w : aux_sym_9762 K | ∃ g, auxDef_13038 w g ∧ g ∉ N}.Finite :=
  exists_of_subgroup_lem ho

end

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80}
variable [NumberField K] {w : aux_sym_9762 K}

theorem aux_eq_lem_14395 (E : AuxNs6421 w) {N q : ℕ} (hw : ¬ auxDef_12889 w N)
    {g : RingAut auxDef_6726} (hg : ringHomPrimeNormDef_2 E.e q g)
    {z : auxDef_6726} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.aux_iff_lem_1166, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (aux_sym_9762.norm_eq_lem_85 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (aux_sym_9762.norm_le_lem_17 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80} [NumberField K] {w : aux_sym_9762 K}

theorem aux_eq_lem_976 (E : AuxNs6421 w) {N : ℕ} (hw : ¬ auxDef_12889 w N)
    {g : auxDef_8156 K} (hg : E.auxDef_13992 g) {z : auxDef_6726}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using aux_eq_lem_14395 E hw hg hz

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField IsDedekindDomain WithZero
variable {K : intermediateFieldDef_80} [NumberField K] {w : aux_sym_9762 K}

theorem alg_hom_eq_lem_267 (E : AuxNs6421 w) :
    aux_sym_9762.idealAlgHomNormDef_2 (E.e.comp (algebraMap K auxDef_6726)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem norm_iff_lem_36 (E : AuxNs6421 w) {a : K} :
    w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := aux_sym_9762.norm_iff_lem_17 (E.e.comp (algebraMap K auxDef_6726)) (z := a)
  rwa [alg_hom_eq_lem_267] at this

end aux_sym_4781.AuxNs6036

end
