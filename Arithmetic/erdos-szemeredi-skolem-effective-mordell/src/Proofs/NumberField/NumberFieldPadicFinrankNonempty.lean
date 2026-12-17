import Proofs.IntermediateField.IntermediateFieldNumberFieldIdeal
import Proofs.Galois.GaloisIntermediateFieldNumberField16
import Proofs.Scheme.SchemeNumberFieldRingHom2

set_option linter.unusedSectionVars false
namespace AuxNs372

open NumberField AuxNs1944
variable {K : AuxStruct297} [NumberField K]

theorem aux_nonempty_lem_14 (w : AuxNs5604 K) : Nonempty (AuxNs79 w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, h_step_38512, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* PadicAlgCl p := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 aux_sym_4014) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 aux_sym_4014))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 aux_sym_4014), R.IsPrime → (p : 𝓞 aux_sym_4014) ∈ R → ∀ n : ℤ,
      (n : 𝓞 aux_sym_4014) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 aux_sym_10106 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using aux_sym_10106))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 aux_sym_4014) ∈ IntermediateFieldNumberFieldNs22.aux_sym_7269 e := by
    change ‖e ((p : 𝓞 aux_sym_4014) : aux_sym_4014)‖ < 1
    rw [show ((p : 𝓞 aux_sym_4014) : aux_sym_4014) = p from map_natCast (algebraMap (𝓞 aux_sym_4014) aux_sym_4014) p, map_natCast,
      AuxNs5077.norm_iff_lem_26]
  have aux_sym_1112 : (p : 𝓞 aux_sym_4014) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at h_step_38512
  obtain ⟨g, hg⟩ := aux_sym_2246.aux_lem_28708 ℚ (IntermediateFieldNumberFieldNs22.aux_sym_7269 e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime aux_sym_1112])
  exact ⟨⟨p, e.comp (g : aux_sym_4014 →+* aux_sym_4014), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem AuxNs79.aux_iff_lem_249 {w : AuxNs5604 K} (E : AuxNs79 w) (n : ℤ) : aux_sym_4569 w n ↔ (E.p : ℤ) ∣ n := by
  rw [aux_sym_4569, E.above, show (((n : 𝓞 K) : K) : aux_sym_4014) = n from map_intCast (algebraMap (𝓞 K) aux_sym_4014) n,
    map_intCast, AuxNs5077.norm_lem_9, Padic.norm_intCast_lt_one_iff]

theorem aux_lem_5192 {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (AuxNs5604 K), (∀ w, w ∈ S ↔ aux_sym_4569 w n) ∧
    ∏ w ∈ S, aux_sym_225 w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : AuxNs5604 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, aux_sym_4569, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end AuxNs372
