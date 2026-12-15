import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart12
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem artin_galois_eq_of_ideal_prime_lem_20 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (polynomial_rings_eq_lem_1442 : q ≠ ⊥) (a : K)
    (ha : a ≠ 0) : ∃ D N : 𝓞 K, D ∉ q ∧
      (a * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N ∨
        a⁻¹ * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hx0 : algebraMap (𝓞 K) K x ≠ 0 := by
    intro h; rw [h, zero_div] at hxy; exact ha hxy.symm
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) polynomial_rings_eq_lem_1442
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
private theorem artin_galois_prop_of_ideal_prime_lem_20 (q : Ideal (𝓞 K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsPrime)
    (hQq : Q.under (𝓞 K) = q) (b : K) (D N : 𝓞 K) (hD : D ∉ q)
    (h_step_hyp_39484 : b * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) (X Y : 𝓞 M) (hX : X ∉ Q)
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
    rw [← h_step_hyp_39484, map_mul, ← hXY]
    ring
  have h4 : X * algebraMap (𝓞 K) (𝓞 M) D ∈ Q := h3 ▸ Q.mul_mem_left Y h1
  rcases hQ.mem_or_mem h4 with h | h
  · exact hX h
  · exact h2 h

omit [IsGalois K M] in
private theorem artin_galois_mem_of_ideal_lem_6 (q : Ideal (𝓞 K)) (hq : q.IsMaximal) (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) (hQq : Q.under (𝓞 K) = q) (a : Kˣ)
    (ha : Units.map (algebraMap K M : K →* M) a ∈ IsAbsIdealExistsPred M Q 0) : a ∈ IsAbsIdealExistsPred K q 0 := by
  have h_ideal_hyp_104 : q.IsPrime := hq.isPrime
  have hQP : Q.IsPrime := hQ.isPrime
  rw [artin_galois_mem_of_ideal_prime_lem_12] at ha ⊢
  obtain ⟨X, Y, hX, hY, hXY, -⟩ := ha
  have h_step_hyp_10006 : algebraMap K M (a : K) * (Y : M) = (X : M) := hXY
  have polynomial_rings_eq_lem_1442 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField K)
  obtain ⟨D, N, hD, h | h⟩ := artin_galois_eq_of_ideal_prime_lem_20 q h_ideal_hyp_104 polynomial_rings_eq_lem_1442 (a : K) a.ne_zero
  · have hN := artin_galois_prop_of_ideal_prime_lem_20 q Q hQP hQq (a : K) D N hD h X Y hX h_step_hyp_10006
    exact ⟨N, D, hN, hD, h.symm ▸ rfl, by simp⟩
  · have hYX : algebraMap K M ((a : K)⁻¹) * (X : M) = (Y : M) := by
      rw [← h_step_hyp_10006, map_inv₀, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
    have hN := artin_galois_prop_of_ideal_prime_lem_20 q Q hQP hQq _ D N hD h Y X hY hYX
    refine ⟨D, N, hD, hN, ?_, by simp⟩
    change (a : K) * algebraMap (𝓞 K) K N = algebraMap (𝓞 K) K D
    rw [← h, ← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]

omit [IsGalois K M] in
private theorem artin_galois_mem_of_ideal_lem_24 (S : Finset (Ideal (𝓞 K))) (a : Kˣ) (ha : a ∈ idealIdealDef_4 K S) :
    Units.map (algebraMap K M : K →* M) a ∈ idealIdealDef_60 K M S := by
  simp only [idealIdealDef_60, Subgroup.mem_iInf]
  rintro Q ⟨hQ, h_lt_hyp_898⟩
  have hq : (Q.under (𝓞 K)).IsMaximal := by have := hQ; infer_instance
  simp only [idealIdealDef_4, Subgroup.mem_iInf] at ha
  have h := ha (Q.under (𝓞 K)) ⟨hq, h_lt_hyp_898⟩
  have h_ideal_hyp_104 := hq.isPrime
  have hQP := hQ.isPrime
  rw [artin_galois_mem_of_ideal_prime_lem_12] at h ⊢
  obtain ⟨x, y, hx, hy, hxy, -⟩ := h
  refine ⟨algebraMap (𝓞 K) (𝓞 M) x, algebraMap (𝓞 K) (𝓞 M) y, hx, hy, ?_, by simp⟩
  change algebraMap K M (a : K) * algebraMap K M (y : K) = algebraMap K M (x : K)
  rw [← map_mul, hxy]

private theorem artin_galois_exists_of_ideal_lem (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (u : Mˣ) (hu : u ∈ idealIdealDef_60 K M S)
    (hfix : σ (u : M) = u) : ∃ a ∈ idealIdealDef_4 K S, Units.map (algebraMap K M : K →* M) a = u := by
  have core_arithmetic_eq_lem_7230 : ∀ g : Gal(M/K), g (u : M) = u := by
    have hs : σ ∈ MulAction.stabilizer Gal(M/K) (u : M) := hfix
    intro g
    exact (Subgroup.zpowers_le.mpr hs) (hσ g)
  obtain ⟨a0, ha0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (u : M)).mpr core_arithmetic_eq_lem_7230
  have h0 : a0 ≠ 0 := by
    rintro rfl
    simp only [map_zero] at ha0
    exact u.ne_zero ha0.symm
  have mvpoly_poly_coeff_eq_lem_106 : Units.map (algebraMap K M : K →* M) (Units.mk0 a0 h0) = u :=
    Units.ext (by simpa using ha0)
  refine ⟨Units.mk0 a0 h0, ?_, mvpoly_poly_coeff_eq_lem_106⟩
  simp only [idealIdealDef_4, Subgroup.mem_iInf]
  rintro q ⟨hq, h_mem_hyp_2486⟩
  have := hq
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) q (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le)
  apply artin_galois_mem_of_ideal_lem_6 q hq Q hQ hQq
  rw [mvpoly_poly_coeff_eq_lem_106]
  simp only [idealIdealDef_60, Subgroup.mem_iInf] at hu
  exact hu Q ⟨hQ, hQq ▸ h_mem_hyp_2486⟩

private theorem finrank_prod_mem_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (y : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) y = algebraMap K M (Algebra.norm K y) := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, ← IsGalois.card_aut_eq_finrank,
    ← IsCyclic.image_range_card hσ, Finset.prod_image]
  intro i hi j hj hij
  have ho := orderOf_eq_card_of_forall_mem_zpowers hσ
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) hij

private theorem artin_galois_eq_of_ideal_lem_88 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (z : Additive (idealIdealDef_60 K M S)) (i : ℕ) :
    (((Additive.toMul ((artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S)
      (artin_galois_mem_of_ideal_lem_42 S σ) ^ i) z) : idealIdealDef_60 K M S) : Mˣ) : M) =
      (σ ^ i) (((z.toMul : idealIdealDef_60 K M S) : Mˣ) : M) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]
    rfl

private theorem finrank_eq_of_ideal_lem (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (z : Additive (idealIdealDef_60 K M S)) :
    (((Additive.toMul (sumDef_608 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S)
      (artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M) z) : idealIdealDef_60 K M S) : Mˣ) : M) =
      algebraMap K M (Algebra.norm K (((z.toMul : idealIdealDef_60 K M S) : Mˣ) : M)) := by
  rw [← finrank_prod_mem_lem σ hσ]
  unfold sumDef_608
  induction Module.finrank K M with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← artin_galois_eq_of_ideal_lem_88 S σ z n]
    rfl

theorem finrank_card_le_of_ideal_lem_4 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : Ideal (𝓞 K) → ℕ)
    (hfin : Finite (CardStruct (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M))) :
    (idealIdealDef_20 K M S k).relIndex (idealIdealDef_4 K S) ≤
      Nat.card (CardStruct (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M)) := by
  classical
  set φ := artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ) with hφ
  have det_exists_lem_30 : ∀ x : Additive (idealIdealDef_60 K M S), x ∈ (1 - φ).ker ↔ φ x = x := by
    intro x
    change x - φ x = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have schemes_curves_eq_lem_3492 : ∀ z w : Additive (idealIdealDef_60 K M S),
      (((Additive.toMul z : idealIdealDef_60 K M S) : Mˣ) : M) =
        (((Additive.toMul w : idealIdealDef_60 K M S) : Mˣ) : M) → z = w := by
    intro z w h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  let ι : idealIdealDef_4 K S →* idealIdealDef_60 K M S :=
    ((Units.map (algebraMap K M : K →* M)).comp (idealIdealDef_4 K S).subtype).codRestrict _
      (fun a => artin_galois_mem_of_ideal_lem_24 S a a.2)
  have h_step_hyp_25472 : ∀ x : Additive (idealIdealDef_4 K S), MonoidHom.toAdditive ι x ∈ (1 - φ).ker := by
    intro x
    rw [det_exists_lem_30]
    apply schemes_curves_eq_lem_3492
    change σ (algebraMap K M ((Additive.toMul x : idealIdealDef_4 K S) : Kˣ)) =
      algebraMap K M ((Additive.toMul x : idealIdealDef_4 K S) : Kˣ)
    exact AlgEquiv.commutes σ _
  let ψ : Additive (idealIdealDef_4 K S) →+ (1 - φ).ker := (MonoidHom.toAdditive ι).codRestrict _ h_step_hyp_25472
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b h
      have h' := congrArg (fun y : (1 - φ).ker =>
        (((Additive.toMul (y : Additive (idealIdealDef_60 K M S)) : idealIdealDef_60 K M S) : Mˣ) : M)) h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact (algebraMap K M).injective h'
    · rintro ⟨y, hy⟩
      rw [det_exists_lem_30] at hy
      obtain ⟨a, ha, hay⟩ := artin_galois_exists_of_ideal_lem S σ hσ ((Additive.toMul y : idealIdealDef_60 K M S) : Mˣ)
        (Additive.toMul y).2 (congrArg (fun w : Additive (idealIdealDef_60 K M S) =>
          (((Additive.toMul w : idealIdealDef_60 K M S) : Mˣ) : M)) hy)
      refine ⟨Additive.ofMul ⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      apply schemes_curves_eq_lem_3492
      exact congrArg (fun v : Mˣ => (v : M)) hay
  let e := AddEquiv.ofBijective ψ hψ
  let L := (idealIdealDef_20 K M S k).subgroupOf (idealIdealDef_4 K S)
  let F : (1 - φ).ker →+ Additive (idealIdealDef_4 K S ⧸ L) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' L)).comp e.symm.toAddMonoidHom
  have hFs : Function.Surjective F := by
    intro t
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective L (Additive.toMul t)
    refine ⟨e (Additive.ofMul s), ?_⟩
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm (e (Additive.ofMul s))))) = t
    rw [AddEquiv.symm_apply_apply, toMul_ofMul, hs, ofMul_toMul]
  have hN : (sumDef_608 φ (Module.finrank K M)).range.addSubgroupOf (1 - φ).ker ≤ F.ker := by
    intro y hy
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp hy
    let nz : idealIdealDef_4 K S := ⟨Units.map (Algebra.norm K : M →* K)
      ((Additive.toMul z : idealIdealDef_60 K M S) : Mˣ), artin_galois_mem_of_ideal_lem_34 S _ (Additive.toMul z).2⟩
    have h_norm_hyp_18 : e (Additive.ofMul nz) = y := by
      apply Subtype.ext
      apply schemes_curves_eq_lem_3492
      rw [← hz]
      exact (finrank_eq_of_ideal_lem S σ hσ z).symm
    have hsy : e.symm y = Additive.ofMul nz := by rw [← h_norm_hyp_18, AddEquiv.symm_apply_apply]
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm y))) = 0
    rw [hsy, toMul_ofMul, ← ofMul_one]
    congr 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact artin_galois_mem_of_ideal_lem_12 S k _
  let G := QuotientAddGroup.lift _ F hN
  have h_le_hyp_6126 : Function.Surjective G := by
    intro t
    obtain ⟨y, rfl⟩ := hFs t
    exact ⟨QuotientAddGroup.mk y, rfl⟩
  change Nat.card (idealIdealDef_4 K S ⧸ L) ≤ Nat.card (CardStruct φ (Module.finrank K M))
  exact Nat.card_le_card_of_surjective (α := CardStruct φ (Module.finrank K M)) G h_le_hyp_6126

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
