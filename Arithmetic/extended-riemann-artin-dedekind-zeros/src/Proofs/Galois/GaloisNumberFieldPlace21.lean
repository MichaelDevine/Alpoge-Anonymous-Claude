import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlace17
import Proofs.Galois.GaloisNumberFieldPlace39

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

noncomputable def idealFinsetMultisetDef (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod

theorem ne_of_ideal_finset_lem_2 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : aux_decl_429 K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : idealFinsetMultisetDef S I ≠ ⊥ ∧ IsCoprime (idealFinsetMultisetDef S I) m := by
  constructor
  · intro h
    have hd : idealFinsetMultisetDef S I ∣ I := by
      have h1 : idealFinsetMultisetDef S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, h_step_32101⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have aux_sym_2439 : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have h_step_38416 : q.IsPrime := (Ideal.prime_iff_isPrime aux_sym_2439).mp hqp
    have h_step_44009 : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime aux_sym_2439 h_step_38416
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', h_step_5646, h_step_40849⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at h_step_40849
      apply h_step_32101
      apply hS
      unfold aux_decl_429
      rw [Multiset.mem_toFinset, h_step_40849]
      exact h_step_5646
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra aux_sym_8036
    exact hnot ((h_step_44009.eq_of_le aux_sym_8036 le_sup_left).symm ▸ le_sup_right)

private theorem eq_of_ideal_finset_lem_6 (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (aux_sym_5952 : J ≠ ⊥) : idealFinsetMultisetDef S (I * J) = idealFinsetMultisetDef S I * idealFinsetMultisetDef S J := by
  unfold idealFinsetMultisetDef
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]

private theorem ideal_eq_of_finset_lem (S : Finset (Ideal (𝓞 K))) : idealFinsetMultisetDef S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold idealFinsetMultisetDef
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private theorem eq_of_ideal_lem_86 (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : aux_sym_28.idealDef_102 (M := M) hI = aux_sym_28.idealDef_102 aux_sym_5952 := by
  subst h
  rfl

private theorem of_ideal_lem_14 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : aux_sym_28.aux_sym_5508 K M m) :
    IsUnit x := by
  have : IsCancelMul (aux_sym_28.aux_sym_5508 K M m) := aux_sym_28.aux_lem_20153 K M m
  have : Finite (aux_sym_28.aux_sym_5508 K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [aux_sym_28.card_eq_lem_129]
    exact (lt_of_ideal_lem_3 (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : aux_sym_28.aux_sym_5508 K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem ideal_ne_zero_of_finset_lem (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : aux_decl_429 K m ⊆ S) :
    ∃ Φ : Kˣ →* (aux_sym_28.aux_sym_5508 K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : aux_sym_28.aux_sym_5508 K M m) =
        aux_sym_28.idealDef_102 (ne_of_ideal_finset_lem_2 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : aux_sym_28.aux_sym_5508 K M m →* (aux_sym_28.aux_sym_5508 K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => of_ideal_lem_14 m hm x)
  let c : 𝓞 K → (aux_sym_28.aux_sym_5508 K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (aux_sym_28.idealDef_102 (ne_of_ideal_finset_lem_2 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← aux_sym_28.aux_eq_lem_9076 (K := K) (M := M) (m := m)]
    apply eq_of_ideal_lem_86
    rw [Ideal.span_singleton_one, ideal_eq_of_finset_lem]
  have h_step_41487 : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← aux_sym_28.eq_of_ideal_lem_38]
    apply eq_of_ideal_lem_86
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact eq_of_ideal_finset_lem_6 S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    rw [div_eq_div_iff_mul_eq_mul, ← h_step_41487 x y' hx hy', ← h_step_41487 x' y hx' hy, h]
  have h_step_15781 : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have h_step_40688 : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply h_step_15781
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ h_step_15781).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ h_step_15781).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (aux_sym_28.aux_sym_5508 K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [h_step_40688 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [h_step_40688 (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          h_step_41487 _ _ (hnum a) (hnum b), h_step_41487 _ _ (hden a) (hden b), mul_div_mul_comm] }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (aux_sym_28.aux_sym_5508 K M m)ˣ) : aux_sym_28.aux_sym_5508 K M m) = _
  rw [h_step_40688 a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl

end AuxNs5869

end AuxNs3766

end AuxNs288
