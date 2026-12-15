module

public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisEq
public import Proofs.ArtinGalois.FieldIdealZmod

@[expose] public section

namespace AnalyticZeroFree

open Real Filter NumberField

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem ideal_norm_ideal_discr_dvd_lem {P : ℕ} (hP : P ∈ primeAbsDef_8 L) {𝔓 : Ideal (𝓞 L)}
    (h_step_hyp_63464 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) :
    Ideal.absNorm 𝔓 = P ∧ ¬ (P : ℤ) ∣ discr L := by
  obtain ⟨hPp, h1⟩ := hP
  unfold idealDiscrPrimeDef at h1
  split_ifs at h1 with hc
  swap
  · exact absurd h1 zero_ne_one
  refine ⟨?_, hc.2⟩
  have hB : Finite {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} :=
    (prime_spectrum_ideal_abs_eq_lem (L := L) P).to_subtype
  have coeff_ne_zero_of_val_lem : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h1
    exact zero_ne_one h1
  rw [div_eq_one_iff_eq coeff_ne_zero_of_val_lem, Nat.cast_inj] at h1
  let f : {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
      IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) Q} →
      {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} := fun Q => ⟨Q.1, Q.2.1⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext (by
    have := congrArg (fun Q => Q.1) hab
    simpa [f] using this)
  obtain ⟨a, ha⟩ := (hf.bijective_of_nat_card_le h1.ge).2 ⟨𝔓, h_step_hyp_63464⟩
  have ha' : a.1 = 𝔓 := congrArg Subtype.val ha
  have hF := a.2.2
  rw [ha'] at hF
  exact (artin_galois_iff_of_ideal_prime_lem_6 hPp h_step_hyp_63464).1 hF

omit [IsGalois ℚ L] in
theorem zmod_eq_of_ideal_lem_2 {P : ℕ} [hPf : Fact P.Prime] {𝔓 : Ideal (𝓞 L)}
    (h_step_hyp_63464 : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) :
    ∃ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι = 𝔓 := by
  have hP := hPf.out
  have hmax := artin_galois_prop_of_ideal_prime_lem hP h_step_hyp_63464
  have := artin_galois_finite_of_ideal_prime_lem_2 hP h_step_hyp_63464
  let := Ideal.Quotient.field 𝔓
  have h_mem_hyp_1020 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have := h_step_hyp_63464.2
    have h := Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})
    have hm : (P : ℤ) ∈ 𝔓.under ℤ := by rw [← h]; exact Ideal.subset_span rfl
    simpa [Ideal.under, Ideal.mem_comap] using hm
  have : CharP (𝓞 L ⧸ 𝔓) P := by
    refine (CharP.charP_iff_prime_eq_zero hP).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    simpa using h_mem_hyp_1020
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have : Module.Finite (ZMod P) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  let j := IsAlgClosed.lift (R := ZMod P) (S := 𝓞 L ⧸ 𝔓) (M := AlgebraicClosure (ZMod P))
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk 𝔓), ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ j.toRingHom.injective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem finrank_card_eq_of_discr_prime_lem {P : ℕ} [Fact P.Prime] (hd : ¬ (P : ℤ) ∣ discr L)
    (σ : L ≃ₐ[ℚ] L) :
    idealDiscrPrimeDef L σ P =
      (Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P} : ℝ) /
        Module.finrank ℚ L := by
  classical
  have hP : P.Prime := Fact.out
  let h_ne_hyp_174 := (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)
  let T := {Q : Ideal (𝓞 L) // Q ∈ h_ne_hyp_174 ∧ IsArithFrobAt ℤ σ Q}
  let S := {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P}
  have det_exists_lem_30 : ∀ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι ∈ h_ne_hyp_174 := fun ι =>
    ⟨(AnalyticZeroFree.Field.ideal_prop_of_zmod_lem P ι).1.isPrime, (AnalyticZeroFree.Field.ideal_prop_of_zmod_lem P ι).2⟩
  let g : S → T := fun ι =>
    ⟨RingHom.ker ι.1, det_exists_lem_30 ι.1, (AnalyticZeroFree.Field.artin_galois_iff_of_zmod_lem P ι.1 σ).1 ι.2⟩
  have h_step_hyp_26934 : ∀ Q : T, Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ ∧
      Finite {ι : S // g ι = Q} := by
    intro Q
    obtain ⟨ι₀, h_inj_hyp_350⟩ := zmod_eq_of_ideal_lem_2 (L := L) Q.2.1
    let e : {ι : S // g ι = Q} ≃
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} :=
      { toFun := fun ι => ⟨ι.1.1, by
          have h := congrArg Subtype.val ι.2
          simp only [g] at h
          change RingHom.ker ι.1.1 = RingHom.ker ι₀
          rw [h, h_inj_hyp_350]⟩
        invFun := fun ι => ⟨⟨ι.1, (AnalyticZeroFree.Field.artin_galois_iff_of_zmod_lem P ι.1 σ).2 (by
            have h : RingHom.ker ι.1 = Q.1 := by rw [ι.2, h_inj_hyp_350]
            rw [h]; exact Q.2.2)⟩, Subtype.ext (by
            change RingHom.ker ι.1 = Q.1
            rw [ι.2, h_inj_hyp_350])⟩
        left_inv := fun ι => rfl
        right_inv := fun ι => rfl }
    have hinj := AnalyticZeroFree.Field.inj_zmod_eq_lem_2 P ι₀
    have h_closed_hyp_32 := AnalyticZeroFree.Field.abs_zmod_eq_lem_16 P ι₀
    have hcard : Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ := by
      rw [Nat.card_congr e, h_closed_hyp_32, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_fin, h_inj_hyp_350]
    refine ⟨hcard, ?_⟩
    have : Finite (Set.range (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) =>
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀)) := Set.finite_range _
    rw [← h_closed_hyp_32] at this
    exact Finite.of_equiv _ e.symm
  have hTfin : Finite T :=
    ((prime_spectrum_ideal_abs_eq_lem (L := L) P).subset fun Q hQ => hQ.1).to_subtype
  have : Fintype T := Fintype.ofFinite T
  have : ∀ Q : T, Finite {ι : S // g ι = Q} := fun Q => (h_step_hyp_26934 Q).2
  have hS : Nat.card S = ∑ Q : T, Q.1.inertiaDeg ℤ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    exact Finset.sum_congr rfl fun Q _ => (h_step_hyp_26934 Q).1
  have hg : ∀ Q : T, Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_hyp_174} * Q.1.inertiaDeg ℤ =
      Module.finrank ℚ L := fun Q => ideal_finrank_mem_of_discr_lem hP hd Q.2.1
  have hmul : Nat.card S * Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_hyp_174} =
      Nat.card T * Module.finrank ℚ L := by
    rw [hS, Finset.sum_mul]
    calc ∑ Q : T, Q.1.inertiaDeg ℤ * Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_hyp_174}
        = ∑ _Q : T, Module.finrank ℚ L :=
          Finset.sum_congr rfl fun Q _ => by rw [mul_comm]; exact hg Q
      _ = Nat.card T * Module.finrank ℚ L := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hB : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ h_ne_hyp_174} : ℝ) ≠ 0 := by
    exact_mod_cast ideal_card_ne_zero_of_prime_lem hP
  have core_arithmetic_exists_lem_828 : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  unfold idealDiscrPrimeDef
  simp only [hP, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [div_eq_div_iff hB core_arithmetic_exists_lem_828]
  exact_mod_cast (by rw [mul_comm (Nat.card T)] at hmul; linarith [hmul] : _ = _)

end AnalyticZeroFree
