module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.Galois.GaloisNumberFieldFinrank6
public import Proofs.Galois.GaloisNumberFieldFinrankMem

@[expose] public section

namespace aux_sym_10207.AuxNs6470.GaloisNumberFieldNs118

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem aux_lem_9787 (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) := by
  refine (Ideal.absNorm_ne_zero_iff v.asIdeal).1 ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem card_le_lem_436 (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  haveI := aux_lem_9787 v
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

theorem ideal_card_eq_lem (I : Ideal (𝓞 F)) : Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Galois

variable [IsGalois F E]

theorem card_eq_of_ideal_lem_2 (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    Nat.card (𝓞 E ⧸ Q) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ v.asIdeal.inertiaDegIn (𝓞 E) := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(E/F), hnorm]

theorem card_iff_of_ideal_lem (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [hQ : Q.LiesOver v.asIdeal] (j : ℕ) :
    (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      v.asIdeal.inertiaDegIn (𝓞 E) ∣ j := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hQ.over]; exact v.isMaximal)
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field Q
  haveI := aux_lem_9787 v
  have aux_sym_5010 := card_le_lem_436 v
  have hcard := card_eq_of_ideal_lem_2 v Q
  haveI : Finite (𝓞 E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQ.over)
  haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have h_step_37999 : Fintype.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
    Nat.card_eq_fintype_card.symm
  have hrank : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) = v.asIdeal.inertiaDegIn (𝓞 E) := by
    have h := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 E ⧸ Q)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective aux_sym_5010 h).symm
  have hiff : (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) ^ j = 1 := by
    rw [DFunLike.ext_iff]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, h_step_37999,
      AlgEquiv.one_apply]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy := h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hy
      exact hy.symm
    · intro h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      exact (h _).symm
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]

theorem aux_eq_lem_6069 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    {x ∈ idealAlgHomCardDef_3 (L := E) v j | x.2 = 1}.ncard =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then (v.asIdeal.primesOver (𝓞 E)).ncard else 0 := by
  have h_step_10179 : {x ∈ idealAlgHomCardDef_3 (L := E) v j | x.2 = 1} =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        (fun Q => (Q, (1 : Gal(E/F)))) '' v.asIdeal.primesOver (𝓞 E) else ∅ := by
    ext ⟨Q, x⟩
    split_ifs with hf
    · constructor
      · rintro ⟨⟨hQ, h_step_40344, -⟩, hx⟩
        exact ⟨Q, ⟨hQ, ⟨h_step_40344.symm⟩⟩, by rw [show x = 1 from hx]⟩
      · rintro ⟨Q', ⟨hQ', h_step_15984⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨hQ', h_step_15984.over.symm, fun y => ?_⟩, rfl⟩
        rw [one_smul]
        exact (card_iff_of_ideal_lem v Q' j).2 hf y
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨⟨hQ, h_step_40344, h⟩, hx⟩
      haveI := hQ
      haveI : Q.LiesOver v.asIdeal := ⟨h_step_40344.symm⟩
      refine hf ((card_iff_of_ideal_lem v Q j).1 fun y => ?_)
      have hy := h y
      rwa [show x = 1 from hx, one_smul] at hy
  rw [h_step_10179]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · exact Set.ncard_empty _

theorem aux_lem_30514 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (idealAlgHomCardDef_3 (L := E) v j).ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E) := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨⟨Q, hQ, h_step_40344⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  haveI := hQ
  haveI := h_step_40344
  have h1 := aux_sym_10207.AuxNs135.AuxNs5868.finrank_card_of_galois_lem v j Q hQ h_step_40344.over.symm
  have h_step_43486 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_step_43486
  rw [card_eq_of_ideal_lem_2 v Q, ← pow_mul, ← h_step_43486] at h1
  have h2 := Nat.pow_right_injective (card_le_lem_436 v) h1
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    rw [← h_step_43486, h0, mul_zero, mul_zero] at hd
    exact hd rfl
  exact Nat.eq_of_mul_eq_mul_left hf (by rw [← h2]; ring)

theorem alg_hom_comap_eq_lem_3 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}.ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard := by
  have h_step_5657 : HeightOneSpectrum.asIdeal ''
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      v.asIdeal.primesOver (𝓞 E) := by
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hQ, h_step_40344⟩
      have aux_sym_8036 : Q ≠ ⊥ := by
        intro h
        have aux_sym_6589 := h_step_40344.over
        rw [h] at aux_sym_6589
        exact v.ne_bot (aux_sym_6589.trans
          (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))))
      exact ⟨⟨Q, hQ, aux_sym_8036⟩, h_step_40344.over.symm, rfl⟩
  rw [← h_step_5657, Set.ncard_image_of_injective _ fun a b h => HeightOneSpectrum.ext h]

theorem ideal_alg_hom_le_lem_4 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    ∑ᶠ (aux_sym_8840 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : aux_sym_8840.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ aux_sym_8840.2 ∧
          Ideal.absNorm aux_sym_8840.1.asIdeal ^ aux_sym_8840.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / aux_sym_8840.2 =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        ((v.asIdeal.primesOver (𝓞 E)).ncard : ℂ) / ((j / v.asIdeal.inertiaDegIn (𝓞 E) : ℕ) : ℂ)
      else 0 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  set f := v.asIdeal.inertiaDegIn (𝓞 E) with h_step_3303
  set A := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}
    with h_step_49589
  have hf : 0 < f := by
    obtain ⟨⟨Q, hQ, h_step_40344⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    haveI := hQ
    haveI := h_step_40344
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := card_eq_of_ideal_lem_2 v Q
    rw [← h_step_3303, h0, pow_zero] at h
    haveI : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← h_step_40344.over]; exact v.isMaximal)
    letI := Ideal.Quotient.field Q
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [h]; exact one_ne_zero)
    exact absurd h (Finite.one_lt_card (α := 𝓞 E ⧸ Q)).ne'
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by rw [ideal_card_eq_lem]; exact card_le_lem_436 v
  have h_step_28198 : ∀ w ∈ A, ∀ k : ℕ,
      Ideal.absNorm w.asIdeal ^ k = Ideal.absNorm v.asIdeal ^ j ↔ f * k = j := by
    intro w hw k
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
    have hw' : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
      rw [ideal_card_eq_lem, ideal_card_eq_lem, card_eq_of_ideal_lem_2 v w.asIdeal]
    rw [hw', ← pow_mul]
    exact (Nat.pow_right_injective h2).eq_iff
  have h_step_2914 : A.Finite := aux_sym_10207.AuxNs135.AuxNs5868.aux_lem_22786 (K := F) E v
  have hS : {aux_sym_8840 : HeightOneSpectrum (𝓞 E) × ℕ |
      aux_sym_8840.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ aux_sym_8840.2 ∧
        Ideal.absNorm aux_sym_8840.1.asIdeal ^ aux_sym_8840.2 = Ideal.absNorm v.asIdeal ^ j} =
      if f ∣ j then (fun w => (w, j / f)) '' A else ∅ := by
    ext ⟨w, k⟩
    split_ifs with h_step_17731
    · constructor
      · rintro ⟨hw, -, hN⟩
        have hk := (h_step_28198 w hw k).1 hN
        refine ⟨w, hw, ?_⟩
        rw [← hk, Nat.mul_div_cancel_left k hf]
      · rintro ⟨w', hw', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hw', Nat.div_pos (Nat.le_of_dvd (by omega) h_step_17731) hf,
          (h_step_28198 w' hw' _).2 (Nat.mul_div_cancel' h_step_17731)⟩
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨hw, -, hN⟩
      exact h_step_17731 ⟨k, ((h_step_28198 w hw k).1 hN).symm⟩
  change ∑ᶠ aux_sym_8840 ∈ {aux_sym_8840 : HeightOneSpectrum (𝓞 E) × ℕ |
      aux_sym_8840.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ aux_sym_8840.2 ∧
        Ideal.absNorm aux_sym_8840.1.asIdeal ^ aux_sym_8840.2 = Ideal.absNorm v.asIdeal ^ j}, (1 : ℂ) / aux_sym_8840.2 = _
  rw [hS]
  split_ifs with h_step_17731
  · rw [finsum_mem_image fun a _ b _ h => (Prod.mk.inj h).1,
      finsum_mem_eq_finite_toFinset_sum _ h_step_2914]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A h_step_2914, h_step_49589, alg_hom_comap_eq_lem_3,
      mul_one_div]
  · exact finsum_mem_empty

end Galois

open scoped Classical in
theorem finrank_ideal_le_of_galois_lem_2 [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    complexSumDef_3 (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v j / j =
      ∑ᶠ (aux_sym_8840 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : aux_sym_8840.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ aux_sym_8840.2 ∧
          Ideal.absNorm aux_sym_8840.1.asIdeal ^ aux_sym_8840.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / aux_sym_8840.2 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have h_step_43486 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_step_43486
  have aux_sym_6653 : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have h_step_28750 := aux_sym_10207.AuxNs135.AuxNs5868.aux_lem_20533 (L := E) v j
  have hnum : ∑ᶠ x ∈ idealAlgHomCardDef_3 (L := E) v j,
      (if x.2 = 1 then (Module.finrank F E : ℂ) else 0) =
      (({x ∈ idealAlgHomCardDef_3 (L := E) v j | x.2 = 1}.ncard : ℕ) : ℂ) * Module.finrank F E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_step_28750, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  unfold complexSumDef_3
  rw [hnum, aux_eq_lem_6069, aux_lem_30514, ideal_alg_hom_le_lem_4 v j hj, ← h_step_43486]
  split_ifs with h_step_17731
  · obtain ⟨t, rfl⟩ := h_step_17731
    have hg0 : (v.asIdeal.primesOver (𝓞 E)).ncard ≠ 0 := fun h => aux_sym_6653 (by rw [← h_step_43486, h, zero_mul])
    have he0 : v.asIdeal.ramificationIdxIn (𝓞 E) ≠ 0 := fun h =>
      aux_sym_6653 (by rw [← h_step_43486, h, zero_mul, mul_zero])
    have aux_sym_706 : v.asIdeal.inertiaDegIn (𝓞 E) ≠ 0 := fun h =>
      aux_sym_6653 (by rw [← h_step_43486, h, mul_zero, mul_zero])
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      simp at hj
    rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero aux_sym_706)]
    push_cast
    field_simp
  · simp

end aux_sym_10207.AuxNs6470.GaloisNumberFieldNs118
