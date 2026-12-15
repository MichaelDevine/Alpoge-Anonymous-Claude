import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionIdeal70
import Proofs.ArtinGalois.DeductionArtinGaloisFinite

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

noncomputable def idealCoprimeIdealDef (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod

theorem coprime_ne_of_ideal_lem_2 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : coreArithmeticDef_100 K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : idealCoprimeIdealDef S I ≠ ⊥ ∧ IsCoprime (idealCoprimeIdealDef S I) m := by
  constructor
  · intro h
    have hd : idealCoprimeIdealDef S I ∣ I := by
      have h1 : idealCoprimeIdealDef S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, h_mem_hyp_2486⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have polynomial_rings_eq_lem_1442 : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have h_ideal_hyp_104 : q.IsPrime := (Ideal.prime_iff_isPrime polynomial_rings_eq_lem_1442).mp hqp
    have h_dvd_hyp_212 : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime polynomial_rings_eq_lem_1442 h_ideal_hyp_104
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', h_step_hyp_6460, h_card_le_hyp_322⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at h_card_le_hyp_322
      apply h_mem_hyp_2486
      apply hS
      unfold coreArithmeticDef_100
      rw [Multiset.mem_toFinset, h_card_le_hyp_322]
      exact h_step_hyp_6460
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra coeff_ne_zero_of_val_lem
    exact hnot ((h_dvd_hyp_212.eq_of_le coeff_ne_zero_of_val_lem le_sup_left).symm ▸ le_sup_right)

private theorem artin_galois_eq_of_ideal_lem_68 (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (matrix_eq_zero_lem_168 : J ≠ ⊥) : idealCoprimeIdealDef S (I * J) = idealCoprimeIdealDef S I * idealCoprimeIdealDef S J := by
  unfold idealCoprimeIdealDef
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]

private theorem ideal_coprime_ne_lem_4 (S : Finset (Ideal (𝓞 K))) : idealCoprimeIdealDef S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold idealCoprimeIdealDef
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private theorem artin_galois_prop_of_ideal_coprime_lem_4 (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : WittSubspaceNs4.cardIdealCoprimeDef (M := M) hI = WittSubspaceNs4.cardIdealCoprimeDef matrix_eq_zero_lem_168 := by
  subst h
  rfl

private theorem artin_galois_prop_of_ideal_lem_6 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : WittSubspaceNs4.IdealCoprimeStruct K M m) :
    IsUnit x := by
  have : IsCancelMul (WittSubspaceNs4.IdealCoprimeStruct K M m) := WittSubspaceNs4.artin_galois_eq_lem_6314 K M m
  have : Finite (WittSubspaceNs4.IdealCoprimeStruct K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [WittSubspaceNs4.card_eq_lem_450]
    exact (artin_galois_lt_of_ideal_lem (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : WittSubspaceNs4.IdealCoprimeStruct K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem ideal_ne_zero_lem_12 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : coreArithmeticDef_100 K m ⊆ S) :
    ∃ Φ : Kˣ →* (WittSubspaceNs4.IdealCoprimeStruct K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : WittSubspaceNs4.IdealCoprimeStruct K M m) =
        WittSubspaceNs4.cardIdealCoprimeDef (coprime_ne_of_ideal_lem_2 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : WittSubspaceNs4.IdealCoprimeStruct K M m →* (WittSubspaceNs4.IdealCoprimeStruct K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => artin_galois_prop_of_ideal_lem_6 m hm x)
  let c : 𝓞 K → (WittSubspaceNs4.IdealCoprimeStruct K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (WittSubspaceNs4.cardIdealCoprimeDef (coprime_ne_of_ideal_lem_2 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← WittSubspaceNs4.ideal_coprime_exists_lem (K := K) (M := M) (m := m)]
    apply artin_galois_prop_of_ideal_coprime_lem_4
    rw [Ideal.span_singleton_one, ideal_coprime_ne_lem_4]
  have h_eq_hyp_7226 : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem]
    apply artin_galois_prop_of_ideal_coprime_lem_4
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact artin_galois_eq_of_ideal_lem_68 S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    rw [div_eq_div_iff_mul_eq_mul, ← h_eq_hyp_7226 x y' hx hy', ← h_eq_hyp_7226 x' y hx' hy, h]
  have h_inj_hyp_94 : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have h_deriv_hyp_20 : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply h_inj_hyp_94
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ h_inj_hyp_94).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ h_inj_hyp_94).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (WittSubspaceNs4.IdealCoprimeStruct K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [h_deriv_hyp_20 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [h_deriv_hyp_20 (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          h_eq_hyp_7226 _ _ (hnum a) (hnum b), h_eq_hyp_7226 _ _ (hden a) (hden b), mul_div_mul_comm] }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (WittSubspaceNs4.IdealCoprimeStruct K M m)ˣ) : WittSubspaceNs4.IdealCoprimeStruct K M m) = _
  rw [h_deriv_hyp_20 a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
