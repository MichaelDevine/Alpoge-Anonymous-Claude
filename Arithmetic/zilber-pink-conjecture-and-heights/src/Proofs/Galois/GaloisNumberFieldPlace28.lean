import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.Galois.GaloisNumberFieldPlaceIff7
import Proofs.Galois.GaloisNumberFieldSubmodule4
import Proofs.Galois.GaloisNumberFieldIdeal7
import Proofs.Galois.GaloisNumberFieldIdeal5
import Proofs.Galois.GaloisNumberFieldIdealExists

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open IsDedekindDomain

private def aux_sym_10391 {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩

private lemma aux_lem_11892 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb

private lemma eq_of_ideal_finset_lem (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (idealSubgroupFinsetDef_5 K M S)) :
    (((((subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)) ^ i) z).toMul :
      idealSubgroupFinsetDef_5 K M S) : Mˣ) = auxDef_8069 K M (σ ^ i) ((z.toMul : idealSubgroupFinsetDef_5 K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [auxDef_8069]
  | succ i ih =>
    rw [pow_succ']
    change auxDef_8069 K M σ ((((subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S)
      (mem_of_ideal_finset_lem_8 S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [auxDef_8069, pow_succ', AlgEquiv.mul_apply]

private lemma finset_prod_mem_of_ideal_lem (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (idealSubgroupFinsetDef_5 K M S)) :
    ((((finsetSumDef_149 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)) n)
      z).toMul : idealSubgroupFinsetDef_5 K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, auxDef_8069 K M (σ ^ i) ((z.toMul : idealSubgroupFinsetDef_5 K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S)
      (mem_of_ideal_finset_lem_8 S σ)) ^ i) z = ∑ i ∈ s, ((subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S)
      (mem_of_ideal_finset_lem_8 S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [finsetSumDef_149, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [eq_of_ideal_finset_lem]

private lemma finrank_alg_hom_eq_of_subgroup_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have h_step_26621 : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← h_step_26621, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]

private lemma eq_zero_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ idealSubgroupFinsetDef_5 K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ idealSubgroupDef M Q.asIdeal 0 := by
    simp only [idealSubgroupFinsetDef_5, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (iff_of_number_field_lem_2 Q u).1 h

private lemma eq_of_finrank_ideal_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : numberFieldIdealDef_4 K (· ∈ S))
    (h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ idealSubgroupFinsetDef_5 K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), auxDef_8069 K M (σ ^ i) x = 1) :
    ∃ y ∈ idealSubgroupFinsetDef_5 K M S, y / auxDef_8069 K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, auxDef_8069, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [finrank_alg_hom_eq_of_subgroup_lem σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : auxDef_8069 K M (σ ^ k) x ∈ idealSubgroupFinsetDef_5 K M S := mem_of_ideal_finset_lem_8 S (σ ^ k) x hx
      have h0 := eq_zero_of_ideal_finset_lem S Q hQ _ hxk
      simp only [auxDef_8069, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, aux_lem_11892 Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have h_step_11660 : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := comap_eq_of_ideal_lem_3 Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [of_comap_lem_7 (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have h_step_26664 : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c h_step_26664
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases aux_sym_989 : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, aux_sym_989, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := exists_of_ideal_finset_lem S hK b aux_sym_989
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let aux_sym_4872 : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have h_step_44830 : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / aux_sym_4872, ?_, ?_⟩
  · simp only [idealSubgroupFinsetDef_5, Subgroup.mem_iInf]
    rintro Q ⟨h_step_30683, h_step_22712⟩
    have aux_sym_6094 : (Q.under (𝓞 K)).IsMaximal := by
      haveI := h_step_30683
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := aux_sym_10391 Q h_step_30683
    let p := aux_sym_10391 (Q.under (𝓞 K)) aux_sym_6094
    refine (iff_of_number_field_lem_2 v (y / aux_sym_4872)).2 ?_
    have e1 : (y : M) = ((y / aux_sym_4872 : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [aux_sym_4872, Units.val_div_eq_div_val, htne]
    have h1 := aux_lem_11892 v ((y / aux_sym_4872 : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := alg_hom_lem_132 p v rfl (fun h => h_step_22712 (h_step_5122 _ aux_sym_6094 h)) (t : K)
    have h3 := ht p h_step_22712
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from h_step_22712)]
      exact h_step_11660 v hex.choose hex.choose_spec.symm h_step_22712
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, auxDef_8069, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      aux_sym_4872, Units.val_mk0, h_step_44830]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp

theorem finrank_card_eq_of_ideal_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : numberFieldIdealDef_4 K (· ∈ S))
    (h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K M p → p ∈ S) :
    Nat.card (auxDef_12638 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (finsetSumDef_149 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ))
      (Module.finrank K M)).ker ≤
      (1 - subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        auxDef_8069 K M (σ ^ i) ((z.toMul : idealSubgroupFinsetDef_5 K M S) : Mˣ) = 1 := by
      have h0 : (finsetSumDef_149 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← finset_prod_mem_of_ideal_lem, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := eq_of_finrank_ideal_lem σ hσ S hK h_step_5122 _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (auxDef_12638 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S)
      (mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
