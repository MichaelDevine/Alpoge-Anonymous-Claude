import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace20
import Proofs.NumberField.NumberFieldPlaceIdeal11
import Proofs.NumberField.NumberFieldPlaceIdealLe21
import Proofs.NumberField.NumberFieldPlaceIdealEqZero4
import Proofs.NumberField.NumberFieldPlaceFinrank77
import Proofs.NumberField.NumberFieldPlaceFinrankLt11
import Proofs.Galois.GaloisNumberFieldPlace19
import Proofs.Galois.GaloisNumberFieldPlace37
import Proofs.Galois.GaloisNumberFieldPlaceEq44
import Proofs.NumberField.NumberFieldPlaceFinrank73

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma finrank_ideal_eq_of_galois_lem {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (aux_sym_2720 : ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal)
    (aux_sym_9599 : ¬ idealDef_114 K F p.asIdeal) :
    (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card = Module.finrank K F ∧
      ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F), Ideal.absNorm P = Ideal.absNorm p.asIdeal := by
  obtain ⟨Q, hQ, hN⟩ := aux_sym_2720
  have aux_sym_6094 : p.asIdeal.IsMaximal := p.isMaximal
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have hqm : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have h1 := Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))
  rw [hN] at h1
  have hqp : Q.under (𝓞 K) = p.asIdeal := by
    have hle : Q.under (𝓞 K) ≤ p.asIdeal := by
      have : (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) ≤ p.asIdeal := h1.ge
      have hpp : p.asIdeal.IsPrime := aux_sym_6094.isPrime
      exact Ideal.IsPrime.le_of_pow_le this
    exact hqm.eq_of_le aux_sym_6094.ne_top hle
  have hlo : Q.LiesOver p.asIdeal := ⟨hqp.symm⟩
  have hf1 : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [hqp] at h1
    have h2 : Ideal.absNorm p.asIdeal ^ Q.inertiaDeg (𝓞 K) = Ideal.absNorm p.asIdeal ^ 1 := by
      rw [pow_one, ← map_pow, ← h1]
    have h3 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have a1 : Ideal.absNorm p.asIdeal ≠ 0 := by
        rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have a2 : Ideal.absNorm p.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]; exact aux_sym_6094.ne_top
      omega
    exact Nat.pow_right_injective h3 h2
  have h_step_19762 : Q.inertia Gal(F/K) = ⊥ := by
    by_contra h
    exact aux_sym_9599 ⟨Q, hQ, hqp, h⟩
  have he1 : Q.ramificationIdx (𝓞 K) = 1 := (AuxNs4586.iff_of_ideal_lem_28).mp h_step_19762
  have h_step_43486 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F) Gal(F/K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(F/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(F/K), he1, hf1, mul_one, mul_one,
    IsGalois.card_aut_eq_finrank] at h_step_43486
  refine ⟨?_, ?_⟩
  · rw [← h_step_43486, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
  · intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    have h_step_1237 : P.IsMaximal := hPp.isMaximal hP0
    have e1 := Ideal.relNorm_eq_pow_of_isMaximal P p.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal P Q Gal(F/K), hf1, pow_one] at e1
    rw [← Ideal.absNorm_relNorm (R := 𝓞 K) (S := 𝓞 F) (I := P), e1]

private lemma aux_injective_lem_130 (R : Type) [CommRing R] [IsDedekindDomain R] :
    Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum R => v.asIdeal) :=
  fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

private lemma sum_lem_41 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℝ)
    (hnorm : ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F),
      Ideal.absNorm P = Ideal.absNorm p.asIdeal) :
    ∑ P ∈ (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).preimage
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
        ((aux_injective_lem_130 (𝓞 F)).injOn),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
      ((IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card : ℝ) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  rw [Finset.sum_preimage (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) _ _
    (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))]
  · rw [Finset.sum_congr rfl (fun P hP => by rw [hnorm P hP]), Finset.sum_const, nsmul_eq_mul]
  · intro I hI hr
    exfalso
    apply hr
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hI
    obtain ⟨hIp, h_step_13768⟩ := hI
    exact ⟨⟨I, hIp, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 I⟩, rfl⟩

private lemma finrank_le_of_galois_number_field_lem {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (A : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hA : ∀ p ∈ A, (∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal) ∧
      ¬ idealDef_114 K F p.asIdeal) (s : ℝ) (hs : 1 < s) :
    (Module.finrank K F : ℝ) * A.primeIdealZetaSum s ≤
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).primeIdealZetaSum s := by
  classical
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← tsum_mul_left,
    tsum_univ fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)]
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) (fun u => ?_)
  let fib : A → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun p =>
    (IsDedekindDomain.primesOverFinset p.1.asIdeal (𝓞 F)).preimage
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
      ((aux_injective_lem_130 (𝓞 F)).injOn)
  have h_step_12338 : ∀ p : A, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s) =
      ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    intro p
    obtain ⟨hc, hn⟩ := finrank_ideal_eq_of_galois_lem p.1 (hA p.1 p.2).1 (hA p.1 p.2).2
    rw [sum_lem_41 p.1 s hn, hc]
  have hdisj : (u : Set A).PairwiseDisjoint fib := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun P hP hQ => hpq ?_
    simp only [fib, Finset.mem_preimage] at hP hQ
    rw [IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot] at hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff q.1.ne_bot] at hQ
    obtain ⟨_, hPl⟩ := hP
    obtain ⟨_, hQl⟩ := hQ
    have e1 := Ideal.over_def P.asIdeal p.1.asIdeal
    have e2 := Ideal.over_def P.asIdeal q.1.asIdeal
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (e1.trans e2.symm))
  calc ∑ p ∈ u, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s)
        = ∑ p ∈ u, ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          Finset.sum_congr rfl fun p _ => h_step_12338 p
    _ = ∑ P ∈ u.biUnion fib, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (aux_sym_28.ideal_lem_12 F hs).sum_le_tsum _ (fun _ _ => by positivity)


theorem finrank_eventually_le_of_galois_lem_3 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Module.finrank K F : ℝ) * (aux_sym_28.idealDef_66 K F m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  classical
  obtain ⟨C1, h1⟩ := aux_sym_28.eventually_nhds_eq_zero_of_number_field_lem F
  obtain ⟨aux_sym_2246, h2⟩ := aux_sym_28.log_eq_zero_of_number_field_lem F
  obtain ⟨aux_sym_6164, h3⟩ := aux_sym_28.ideal_prime_le_of_number_field_lem_2 F
  obtain ⟨aux_sym_8862, h4⟩ := aux_sym_28.finrank_ideal_le_lem_4 (K := K) (M := F) hm
  obtain ⟨aux_sym_11020, h5⟩ := NumberFieldPlaceNs29.log_le_of_number_field_lem_32 F
  obtain ⟨R, hR⟩ := AuxNs5869.aux_lem_20938 (K := K) (M := F)
  set B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := {v | idealDef_114 K F v.asIdeal}
    with hB
  have hBf : B.Finite := by
    refine (R.finite_toSet.preimage (aux_injective_lem_130 (𝓞 K)).injOn).subset ?_
    intro v aux_sym_6589
    exact (hR v.asIdeal).mpr ⟨v.isMaximal, aux_sym_6589⟩
  set n : ℝ := (Module.finrank K F : ℝ) with hn
  have aux_sym_1930 : 0 ≤ n := by positivity
  refine ⟨|C1| + |aux_sym_2246| + |aux_sym_6164| + |aux_sym_8862| + |aux_sym_11020| + n * B.ncard, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with s hsC hs
  obtain ⟨_, _, habs⟩ := hsC
  have hs : 1 < s := hs
  set S := aux_sym_28.idealDef_66 K F m
  set L := Real.log (1 / (s - 1))
  set U := (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
  set aux_sym_7730 := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (Ideal.absNorm P.asIdeal).Prime}
  set aux_sym_3900 := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | ¬ (Ideal.absNorm P.asIdeal).Prime}
  have hU : U.primeIdealZetaSum s ≤ aux_sym_7730.primeIdealZetaSum s + aux_sym_3900.primeIdealZetaSum s := by
    calc U.primeIdealZetaSum s ≤ (aux_sym_7730 ∪ aux_sym_3900).primeIdealZetaSum s :=
          aux_sym_28.aux_le_lem_3843 (fun P _ => by
            by_cases h : (Ideal.absNorm P.asIdeal).Prime
            · exact Or.inl h
            · exact Or.inr h) hs
      _ ≤ _ := aux_sym_28.aux_le_lem_2246 _ _ hs
  have aux_sym_8976 : L - n * S.primeIdealZetaSum s ≤ |C1| + |aux_sym_2246| + |aux_sym_6164| + |aux_sym_8862| := by
    have a := (h2 s hs).2.2
    have b := h3 s hs
    have c := h4 s hs
    have d := (abs_sub_le_iff.mp habs).2
    linarith [le_abs_self C1, le_abs_self aux_sym_2246, le_abs_self aux_sym_6164, le_abs_self aux_sym_8862]
  have aux_sym_10764 : n * S.primeIdealZetaSum s - L ≤ |C1| + |aux_sym_11020| + n * B.ncard := by
    have hsub : S ⊆ (S \ B) ∪ B := fun v aux_sym_6589 => by
      by_cases h : v ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨aux_sym_6589, h⟩
    have e1 : S.primeIdealZetaSum s ≤ (S \ B).primeIdealZetaSum s + B.primeIdealZetaSum s :=
      (aux_sym_28.aux_le_lem_3843 hsub hs).trans (aux_sym_28.aux_le_lem_2246 _ _ hs)
    have e2 : B.primeIdealZetaSum s ≤ B.ncard :=
      NumberField.Set.primeIdealZetaSum_le_card_of_finite hBf (by linarith)
    have aux_sym_7858 : n * (S \ B).primeIdealZetaSum s ≤ U.primeIdealZetaSum s :=
      finrank_le_of_galois_number_field_lem (S \ B) (fun p hp => ⟨hp.1.2, hp.2⟩) s hs
    have aux_sym_755 := h5 s hs
    have d := (abs_sub_le_iff.mp habs).1
    have aux_sym_6595 : n * S.primeIdealZetaSum s ≤ n * (S \ B).primeIdealZetaSum s + n * B.ncard := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_1930
    linarith [le_abs_self C1, le_abs_self aux_sym_11020]
  have hB0 : 0 ≤ n * (B.ncard : ℝ) := mul_nonneg aux_sym_1930 (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · linarith [abs_nonneg aux_sym_2246, abs_nonneg aux_sym_6164, abs_nonneg aux_sym_8862]
  · linarith [abs_nonneg aux_sym_11020, hB0]

end

end AuxNs3766

end AuxNs288
