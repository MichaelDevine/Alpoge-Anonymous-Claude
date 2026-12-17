import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.Galois.GaloisNumberFieldPlaceIff7
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem alg_hom_eq_of_ideal_lem_7 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (aux_sym_2439 : q ≠ ⊥) (a : K)
    (ha : a ≠ 0) : ∃ D N : 𝓞 K, D ∉ q ∧
      (a * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N ∨
        a⁻¹ * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hx0 : algebraMap (𝓞 K) K x ≠ 0 := by
    intro h; rw [h, zero_div] at hxy; exact ha hxy.symm
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) aux_sym_2439
    (Localization.AtPrime q)
  have hnot : ∀ (t w : q.primeCompl), (t : 𝓞 K) * w ∉ q := fun t w h =>
    (hq.mem_or_mem h).elim t.2 w.2
  rcases (ValuationRing.iff_dvd_total.mp inferInstance).total
      (algebraMap (𝓞 K) (Localization.AtPrime q) x)
      (algebraMap (𝓞 K) (Localization.AtPrime q) y) with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (y * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (x * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inr ?_⟩
    rw [← hxy, map_mul, map_mul, inv_div, div_mul_eq_mul_div, div_eq_iff hx0]
    linear_combination hw'
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (x * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (y * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inl ?_⟩
    rw [← hxy, map_mul, map_mul, div_mul_eq_mul_div, div_eq_iff hy0]
    linear_combination hw'

omit [NumberField K] [NumberField M] [IsGalois K M] in
private theorem of_ideal_alg_hom_lem_7 (q : Ideal (𝓞 K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsPrime)
    (hQq : Q.under (𝓞 K) = q) (b : K) (D N : 𝓞 K) (hD : D ∉ q)
    (h_step_34884 : b * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) (X Y : 𝓞 M) (hX : X ∉ Q)
    (hXY : algebraMap K M b * (Y : M) = (X : M)) : N ∉ q := by
  intro hN
  rw [← hQq] at hN hD
  have h1 : algebraMap (𝓞 K) (𝓞 M) N ∈ Q := hN
  have h2 : algebraMap (𝓞 K) (𝓞 M) D ∉ Q := hD
  have h3 : X * algebraMap (𝓞 K) (𝓞 M) D = Y * algebraMap (𝓞 K) (𝓞 M) N := by
    apply RingOfIntegers.ext
    push_cast
    change (X : M) * algebraMap K M (algebraMap (𝓞 K) K D) =
      (Y : M) * algebraMap K M (algebraMap (𝓞 K) K N)
    rw [← h_step_34884, map_mul, ← hXY]
    ring
  have h4 : X * algebraMap (𝓞 K) (𝓞 M) D ∈ Q := h3 ▸ Q.mul_mem_left Y h1
  rcases hQ.mem_or_mem h4 with h | h
  · exact hX h
  · exact h2 h

omit [IsGalois K M] in
private theorem mem_of_ideal_alg_hom_lem (q : Ideal (𝓞 K)) (hq : q.IsMaximal) (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) (hQq : Q.under (𝓞 K) = q) (a : Kˣ)
    (ha : Units.map (algebraMap K M : K →* M) a ∈ idealSubgroupDef M Q 0) : a ∈ idealSubgroupDef K q 0 := by
  have h_step_38416 : q.IsPrime := hq.isPrime
  have hQP : Q.IsPrime := hQ.isPrime
  rw [iff_of_ideal_lem_15] at ha ⊢
  obtain ⟨X, Y, hX, hY, hXY, -⟩ := ha
  have h_step_8798 : algebraMap K M (a : K) * (Y : M) = (X : M) := hXY
  have aux_sym_2439 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField K)
  obtain ⟨D, N, hD, h | h⟩ := alg_hom_eq_of_ideal_lem_7 q h_step_38416 aux_sym_2439 (a : K) a.ne_zero
  · have hN := of_ideal_alg_hom_lem_7 q Q hQP hQq (a : K) D N hD h X Y hX h_step_8798
    exact ⟨N, D, hN, hD, h.symm ▸ rfl, by simp⟩
  · have hYX : algebraMap K M ((a : K)⁻¹) * (X : M) = (Y : M) := by
      rw [← h_step_8798, map_inv₀, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
    have hN := of_ideal_alg_hom_lem_7 q Q hQP hQq _ D N hD h Y X hY hYX
    refine ⟨D, N, hD, hN, ?_, by simp⟩
    change (a : K) * algebraMap (𝓞 K) K N = algebraMap (𝓞 K) K D
    rw [← h, ← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]

omit [IsGalois K M] in
private theorem alg_hom_mem_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (a : Kˣ) (ha : a ∈ idealSubgroupFinsetDef K S) :
    Units.map (algebraMap K M : K →* M) a ∈ idealSubgroupFinsetDef_5 K M S := by
  simp only [idealSubgroupFinsetDef_5, Subgroup.mem_iInf]
  rintro Q ⟨hQ, h_step_22712⟩
  have hq : (Q.under (𝓞 K)).IsMaximal := by have := hQ; infer_instance
  simp only [idealSubgroupFinsetDef, Subgroup.mem_iInf] at ha
  have h := ha (Q.under (𝓞 K)) ⟨hq, h_step_22712⟩
  have h_step_38416 := hq.isPrime
  have hQP := hQ.isPrime
  rw [iff_of_ideal_lem_15] at h ⊢
  obtain ⟨x, y, hx, hy, hxy, -⟩ := h
  refine ⟨algebraMap (𝓞 K) (𝓞 M) x, algebraMap (𝓞 K) (𝓞 M) y, hx, hy, ?_, by simp⟩
  change algebraMap K M (a : K) * algebraMap K M (y : K) = algebraMap K M (x : K)
  rw [← map_mul, hxy]

private theorem alg_hom_eq_of_ideal_subgroup_lem (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (u : Mˣ) (hu : u ∈ idealSubgroupFinsetDef_5 K M S)
    (hfix : σ (u : M) = u) : ∃ a ∈ idealSubgroupFinsetDef K S, Units.map (algebraMap K M : K →* M) a = u := by
  have aux_sym_3246 : ∀ g : Gal(M/K), g (u : M) = u := by
    have hs : σ ∈ MulAction.stabilizer Gal(M/K) (u : M) := hfix
    intro g
    exact (Subgroup.zpowers_le.mpr hs) (hσ g)
  obtain ⟨a0, ha0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (u : M)).mpr aux_sym_3246
  have h0 : a0 ≠ 0 := by
    rintro rfl
    simp only [map_zero] at ha0
    exact u.ne_zero ha0.symm
  have aux_sym_5060 : Units.map (algebraMap K M : K →* M) (Units.mk0 a0 h0) = u :=
    Units.ext (by simpa using ha0)
  refine ⟨Units.mk0 a0 h0, ?_, aux_sym_5060⟩
  simp only [idealSubgroupFinsetDef, Subgroup.mem_iInf]
  rintro q ⟨hq, h_step_32101⟩
  have := hq
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) q (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le)
  apply mem_of_ideal_alg_hom_lem q hq Q hQ hQq
  rw [aux_sym_5060]
  simp only [idealSubgroupFinsetDef_5, Subgroup.mem_iInf] at hu
  exact hu Q ⟨hQ, hQq ▸ h_step_32101⟩

private theorem finrank_alg_hom_eq_of_subgroup_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (y : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) y = algebraMap K M (Algebra.norm K y) := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, ← IsGalois.card_aut_eq_finrank,
    ← IsCyclic.image_range_card hσ, Finset.prod_image]
  intro i hi j hj hij
  have ho := orderOf_eq_card_of_forall_mem_zpowers hσ
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) hij

private theorem of_ideal_finset_lem_3 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (z : Additive (idealSubgroupFinsetDef_5 K M S)) (i : ℕ) :
    (((Additive.toMul ((subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S)
      (mem_of_ideal_finset_lem_8 S σ) ^ i) z) : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M) =
      (σ ^ i) (((z.toMul : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]
    rfl

private theorem finrank_alg_hom_of_ideal_lem (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (z : Additive (idealSubgroupFinsetDef_5 K M S)) :
    (((Additive.toMul (finsetSumDef_149 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S)
      (mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M) z) : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M) =
      algebraMap K M (Algebra.norm K (((z.toMul : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M)) := by
  rw [← finrank_alg_hom_eq_of_subgroup_lem σ hσ]
  unfold finsetSumDef_149
  induction Module.finrank K M with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← of_ideal_finset_lem_3 S σ z n]
    rfl

theorem finrank_card_le_of_ideal_lem_3 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : Ideal (𝓞 K) → ℕ)
    (hfin : Finite (auxDef_6 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M))) :
    (idealSubgroupFinsetDef_3 K M S k).relIndex (idealSubgroupFinsetDef K S) ≤
      Nat.card (auxDef_6 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M)) := by
  classical
  set φ := subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ) with hφ
  have aux_sym_5181 : ∀ x : Additive (idealSubgroupFinsetDef_5 K M S), x ∈ (1 - φ).ker ↔ φ x = x := by
    intro x
    change x - φ x = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have aux_sym_9549 : ∀ z w : Additive (idealSubgroupFinsetDef_5 K M S),
      (((Additive.toMul z : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M) =
        (((Additive.toMul w : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M) → z = w := by
    intro z w h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  let ι : idealSubgroupFinsetDef K S →* idealSubgroupFinsetDef_5 K M S :=
    ((Units.map (algebraMap K M : K →* M)).comp (idealSubgroupFinsetDef K S).subtype).codRestrict _
      (fun a => alg_hom_mem_of_ideal_finset_lem S a a.2)
  have h_step_22532 : ∀ x : Additive (idealSubgroupFinsetDef K S), MonoidHom.toAdditive ι x ∈ (1 - φ).ker := by
    intro x
    rw [aux_sym_5181]
    apply aux_sym_9549
    change σ (algebraMap K M ((Additive.toMul x : idealSubgroupFinsetDef K S) : Kˣ)) =
      algebraMap K M ((Additive.toMul x : idealSubgroupFinsetDef K S) : Kˣ)
    exact AlgEquiv.commutes σ _
  let ψ : Additive (idealSubgroupFinsetDef K S) →+ (1 - φ).ker := (MonoidHom.toAdditive ι).codRestrict _ h_step_22532
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b h
      have h' := congrArg (fun y : (1 - φ).ker =>
        (((Additive.toMul (y : Additive (idealSubgroupFinsetDef_5 K M S)) : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M)) h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact (algebraMap K M).injective h'
    · rintro ⟨y, hy⟩
      rw [aux_sym_5181] at hy
      obtain ⟨a, ha, hay⟩ := alg_hom_eq_of_ideal_subgroup_lem S σ hσ ((Additive.toMul y : idealSubgroupFinsetDef_5 K M S) : Mˣ)
        (Additive.toMul y).2 (congrArg (fun w : Additive (idealSubgroupFinsetDef_5 K M S) =>
          (((Additive.toMul w : idealSubgroupFinsetDef_5 K M S) : Mˣ) : M)) hy)
      refine ⟨Additive.ofMul ⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      apply aux_sym_9549
      exact congrArg (fun v : Mˣ => (v : M)) hay
  let e := AddEquiv.ofBijective ψ hψ
  let L := (idealSubgroupFinsetDef_3 K M S k).subgroupOf (idealSubgroupFinsetDef K S)
  let F : (1 - φ).ker →+ Additive (idealSubgroupFinsetDef K S ⧸ L) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' L)).comp e.symm.toAddMonoidHom
  have hFs : Function.Surjective F := by
    intro t
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective L (Additive.toMul t)
    refine ⟨e (Additive.ofMul s), ?_⟩
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm (e (Additive.ofMul s))))) = t
    rw [AddEquiv.symm_apply_apply, toMul_ofMul, hs, ofMul_toMul]
  have hN : (finsetSumDef_149 φ (Module.finrank K M)).range.addSubgroupOf (1 - φ).ker ≤ F.ker := by
    intro y hy
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp hy
    let nz : idealSubgroupFinsetDef K S := ⟨Units.map (Algebra.norm K : M →* K)
      ((Additive.toMul z : idealSubgroupFinsetDef_5 K M S) : Mˣ), norm_mem_of_ideal_finset_lem_2 S _ (Additive.toMul z).2⟩
    have h_step_7548 : e (Additive.ofMul nz) = y := by
      apply Subtype.ext
      apply aux_sym_9549
      rw [← hz]
      exact (finrank_alg_hom_of_ideal_lem S σ hσ z).symm
    have hsy : e.symm y = Additive.ofMul nz := by rw [← h_step_7548, AddEquiv.symm_apply_apply]
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm y))) = 0
    rw [hsy, toMul_ofMul, ← ofMul_one]
    congr 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact norm_mem_of_ideal_finset_lem S k _
  let G := QuotientAddGroup.lift _ F hN
  have h_step_22058 : Function.Surjective G := by
    intro t
    obtain ⟨y, rfl⟩ := hFs t
    exact ⟨QuotientAddGroup.mk y, rfl⟩
  change Nat.card (idealSubgroupFinsetDef K S ⧸ L) ≤ Nat.card (auxDef_6 φ (Module.finrank K M))
  exact Nat.card_le_card_of_surjective (α := auxDef_6 φ (Module.finrank K M)) G h_step_22058

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
