import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.General.AuxLemmas1418
import Proofs.NumberField.NumberFieldPlaceIdealLe18
import Proofs.NumberField.NumberFieldPlaceFinrankLe97
import Proofs.NumberField.NumberFieldPlaceIdealNeZero7
import Proofs.NumberField.NumberFieldPlaceIdealLe17
import Proofs.NumberField.NumberFieldPlaceFinrankMem2
import Proofs.NumberField.NumberFieldPlaceSubgroupEq2
import Proofs.NumberField.NumberFieldPlaceSubmoduleNe
import Proofs.NumberField.NumberFieldPlaceRingHom2
import Proofs.Galois.GaloisNumberFieldPlaceExists
import Proofs.Galois.GaloisNumberFieldPlaceEq11
import Proofs.Galois.GaloisNumberFieldPlace38
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq28
import Proofs.NumberField.NumberFieldPlaceIdealMem2
import Proofs.NumberField.NumberFieldPlaceSubmoduleLe5
import Proofs.Galois.GaloisNumberFieldPlaceEq20
import Proofs.NumberField.NumberFieldPlaceComplexSurjective
import Proofs.NumberField.NumberFieldIdealSubgroupNeZero
import Proofs.Galois.GaloisNumberFieldIdealEq9
import Proofs.Finset.SubgroupFinsetCardLe2

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem ne_of_ideal_lem_6 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

omit [NumberField K] in
private theorem prod_iff_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (q : Ideal (𝓞 K)) (hq : q.IsMaximal) : (∏ p ∈ S, p) ≤ q ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_le hq.isPrime).mp h
    rwa [← (hS p hp).eq_of_le hq.ne_top hpq]
  · intro h
    exact (Ideal.IsPrime.prod_le hq.isPrime).mpr ⟨q, h, le_rfl⟩

private theorem prod_ne_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    (∏ p ∈ S, p) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  rw [Ideal.zero_eq_bot]
  exact ne_of_ideal_lem_6 p (hS p hp)

private theorem card_le_of_finrank_ideal_lem {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSn : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S)
    (hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K) (k : ℕ)
    (hk : ∀ p ∈ S, AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := by
  calc (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index
      ≤ ∏ p ∈ S, (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k).index := prod_le_of_ideal_finset_lem_2 n S hS k
    _ ≤ ∏ p ∈ S, n ^ 2 * Ideal.absNorm p ^ AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p :=
        Finset.prod_le_prod fun p hp => (ideal_ne_zero_lem_8 hn hζ p (hS p hp) k (hk p hp)).2
    _ = n ^ (2 * (S.card + nrComplexPlaces K)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, finrank_ideal_mem_of_finset_lem_3 n hn.ne' S hS hSn,
          hrank, ← pow_mul, ← pow_add, mul_add]

theorem galois_number_field_le_of_finset_lem {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : aux_sym_851 K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1)
    (aux_sym_8380 : Finset (Ideal (𝓞 K)))
    (aux_sym_4786 : ∀ q ∈ aux_sym_8380, q.IsMaximal ∧ (n : 𝓞 K) ∉ q ∧ ¬ c.modulus ≤ q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        (∀ q ∈ aux_sym_8380, ¬ a ≤ q) ∧ ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ AuxNs3766.idealDef_114 K L p ∧ c.toFun p = ψ (AuxNs3766.aux_decl_111 K L p) := by
  classical
  have aux_sym_1930 : 0 < n := by omega
  have hcx : ∀ v : InfinitePlace K, v.IsComplex := of_place_lem_16 hn hζ
  have hemp : ∀ A : Finset {v : InfinitePlace K // v.IsReal}, A = ∅ := by
    intro A
    ext v
    exact iff_of_false (fun _ => not_isReal_iff_isComplex.mpr (hcx v.1) v.2)
      (Finset.notMem_empty v)
  have hr1 : nrRealPlaces K = 0 := by
    rw [nrRealPlaces, Fintype.card_eq_zero_iff]
    exact ⟨fun v => not_isReal_iff_isComplex.mpr (hcx v.1) v.2⟩
  have hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K := by
    have := card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨S, h_step_39238, h_step_50624, hSn, h_step_6527, aux_sym_446⟩ := ideal_finset_le_lem_3 c.modulus c.aux_sym_10837 n (by omega) aux_sym_8380
    (fun q hq => ⟨(aux_sym_4786 q hq).2.1, (aux_sym_4786 q hq).2.2⟩)
  obtain ⟨k₁, h_step_16754⟩ : ∃ k₁, k₁ = 1 + 2 * ∑ p ∈ S, AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p :=
    ⟨_, rfl⟩
  have hk₁ : ∀ k, k₁ ≤ k → ∀ p ∈ S, 2 * AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p < k := by
    intro k hk p hp
    have := Finset.single_le_sum (f := fun p => AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hsub : ∀ k, k₁ ≤ k → (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).subgroupOf (AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S) =
      (subgroupDef_19 K n).subgroupOf (AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S) := by
    intro k hk
    have hC := le_of_ideal_finset_lem_3 hn hζ S h_step_39238 aux_sym_446 hSn k (hk₁ k hk)
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun h => hC (Subgroup.mem_inf.mpr ⟨x.2, h⟩), fun h => Subgroup.mem_sup_left h⟩
  have h_step_34586 : ∀ k, k₁ ≤ k → (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index ≠ 0 := fun k hk =>
    ne_zero_of_ideal_finset_lem aux_sym_1930 hζ S h_step_39238 k (fun p hp => by have := hk₁ k hk p hp; omega)
  have h_step_789 : ∀ k, k₁ ≤ k →
      (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := fun k hk =>
    card_le_of_finrank_ideal_lem aux_sym_1930 hζ S h_step_39238 hSn hrank k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hsplit : ∀ k, k₁ ≤ k → (idealSubgroupFinsetDef_2 K n S k).index *
      ((subgroupDef_19 K n).subgroupOf (AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S)).index =
        (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index := by
    intro k hk
    rw [← hsub k hk]
    exact eq_of_subgroup_lem_23 _ _
  have hfin : ((subgroupDef_19 K n).subgroupOf (AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S)).index ≠ 0 := by
    intro h0
    have h := hsplit k₁ le_rfl
    rw [h0, mul_zero] at h
    exact h_step_34586 k₁ le_rfl h.symm
  obtain ⟨F, h_step_9216, h_step_54226, h_step_4494⟩ := finset_card_le_of_ideal_lem hn hζ S h_step_39238
  have aux_sym_8976 : n ^ (S.card + nrComplexPlaces K) ≤
      ((subgroupDef_19 K n).subgroupOf (AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S)).index :=
    h_step_9216.trans (card_le_of_subgroup_finset_lem _ _ hfin F h_step_54226 h_step_4494)
  obtain ⟨G₀, h_step_4770, h_step_43979⟩ :=
    subgroup_finset_eq_lem (subgroupDef_19 K n) (AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S) hfin
  obtain ⟨L, fL, aux_sym_7517, h_step_29894, h_step_15454, h_step_13803⟩ := galois_number_field_exists_of_finset_lem aux_sym_1930 hζ G₀
  obtain ⟨hab, aux_sym_5406⟩ := eq_of_galois_lem aux_sym_1930 hζ h_step_13803
  have h_step_25068 : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ S → ¬ AuxNs3766.idealDef_114 K L p := by
    intro p hp hpS
    refine of_galois_ideal_lem_2 aux_sym_1930 hζ h_step_13803 p hp (fun h => hpS (hSn p hp h)) ?_
    intro u hu
    have := h_step_4770 u hu
    simp only [AuxNs3766.AuxNs5869.idealSubgroupFinsetDef, Subgroup.mem_iInf] at this
    exact this p ⟨hp, hpS⟩
  have aux_sym_8921 : n ^ (S.card + nrComplexPlaces K) ≤ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank]
    refine aux_sym_8976.trans ?_
    rw [← h_step_43979]
    exact finrank_card_le_of_galois_lem_3 aux_sym_1930 hζ h_step_13803
  have h_step_10792 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p : Ideal (𝓞 K), p.IsMaximal →
      (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus ≤ p → p ∈ S := by
    intro χ p hp hle
    by_contra hpS
    exact h_step_25068 p hp hpS (of_ideal_complex_lem_2 hab χ p hp hle)
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + ∑ p ∈ S, AuxNs3766.AuxNs5869.aux_sym_199 K c.modulus p +
      ∑ p ∈ S, ∑ χ ∈ AuxNs4586.aux_decl_572 K L, AuxNs3766.AuxNs5869.aux_sym_199 K (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus p :=
    ⟨_, rfl⟩
  have h_step_23447 : k₁ ≤ k := by omega
  have h_step_48542 : ∀ p ∈ S, AuxNs3766.AuxNs5869.aux_sym_199 K c.modulus p ≤ k := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => AuxNs3766.AuxNs5869.aux_sym_199 K c.modulus p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have h_step_25522 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p ∈ S,
      AuxNs3766.AuxNs5869.aux_sym_199 K (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus p ≤ k := by
    intro χ p hp
    have hχ : χ ∈ AuxNs4586.aux_decl_572 K L := by simp [AuxNs4586.aux_decl_572]
    have h1 := Finset.single_le_sum
      (f := fun χ => AuxNs3766.AuxNs5869.aux_sym_199 K (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus p)
      (fun _ _ => Nat.zero_le _) hχ
    have h2 := Finset.single_le_sum (f := fun p => ∑ χ ∈ AuxNs4586.aux_decl_572 K L,
      AuxNs3766.AuxNs5869.aux_sym_199 K (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus p) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨ρ, hρ, -⟩ := aux_lem_16549 n S k h_step_39238 aux_sym_446
  have h_step_42869 : (idealSubgroupFinsetDef_2 K n S k).index ≠ 0 := by
    intro h0
    have h := hsplit k h_step_23447
    rw [h0, zero_mul] at h
    exact h_step_34586 k h_step_23447 h.symm
  have h_step_12739 : (idealSubgroupFinsetDef_2 K n S k).index ≤ n ^ (S.card + nrComplexPlaces K) := by
    have h := hsplit k h_step_23447
    have h2 := h_step_789 k h_step_23447
    have hpos : 0 < n ^ (S.card + nrComplexPlaces K) := pow_pos aux_sym_1930 _
    have h3 : (idealSubgroupFinsetDef_2 K n S k).index * n ^ (S.card + nrComplexPlaces K) ≤
        n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
      calc (idealSubgroupFinsetDef_2 K n S k).index * n ^ (S.card + nrComplexPlaces K)
          ≤ (idealSubgroupFinsetDef_2 K n S k).index * ((subgroupDef_19 K n).subgroupOf (AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S)).index :=
            Nat.mul_le_mul_left _ aux_sym_8976
        _ = (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k).index := h
        _ ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := h2
        _ = n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
            rw [← pow_add, two_mul]
    exact Nat.le_of_mul_le_mul_right h3 hpos
  have : Finite (Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k) := Nat.finite_of_card_ne_zero h_step_42869
  have h_step_12139 : Nat.card (Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k) ≤ Nat.card Gal(L/K) := h_step_12739.trans aux_sym_8921
  obtain ⟨h_step_10021, h_step_5732⟩ := aux_lem_24918 n S k h_step_39238 aux_sym_446 c (hemp _) h_step_50624 h_step_48542 hc
  have hΘ : ∀ χ : Gal(L/K) →* ℂˣ, ∃ θ : Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k →* ℂˣ,
      ∀ ρ' : Ideal (𝓞 K) → Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k, idealFinsetDef_2 K n S k ρ' → ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        idealFinsetDef_6 K S I → (θ (ρ' I) : ℂ) = (AuxNs4586.aux_sym_857 aux_lem_10602 χ).toFun I :=
    fun χ => aux_lem_24918 n S k h_step_39238 aux_sym_446 _ (hemp _) (h_step_10792 χ) (h_step_25522 χ)
      (fun I hI hcop => eq_of_ideal_complex_lem_2 aux_sym_5406 χ I hI hcop)
  choose Θ hΘ using hΘ
  have hpS : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (∏ q ∈ S, q) ≤ p →
      p ∉ S ∧ idealFinsetDef_6 K S p ∧ p ≠ ⊥ := by
    intro p hp hpa
    have hnS : p ∉ S := fun h => hpa ((prod_iff_of_ideal_finset_lem S h_step_39238 p hp).mpr h)
    refine ⟨hnS, fun q hq hle => hnS ?_, ne_of_ideal_lem_6 p hp⟩
    rwa [hp.eq_of_le (h_step_39238 q hq).ne_top hle]
  have hinj : Function.Injective Θ := by
    intro χ χ' hχ
    refine eq_of_galois_ideal_lem hab χ χ' (∏ q ∈ S, q) (prod_ne_of_ideal_finset_lem S h_step_39238) ?_
    intro p hp hpa h_step_5122
    obtain ⟨-, hpr, hpb⟩ := hpS p hp hpa
    apply Units.ext
    rw [← complex_eq_of_ideal_lem_3 hab χ p hp h_step_5122,
      ← complex_eq_of_ideal_lem_3 hab χ' p hp h_step_5122, ← hΘ χ ρ hρ p hpb hpr,
      ← hΘ χ' ρ hρ p hpb hpr, hχ]
  obtain ⟨ψ, hψ⟩ := surjective_of_complex_card_lem hab Θ hinj h_step_12139 h_step_10021
  refine ⟨L, fL, aux_sym_7517, h_step_29894, h_step_15454, hab, ψ, ∏ q ∈ S, q, prod_ne_of_ideal_finset_lem S h_step_39238, ?_, ?_⟩
  · intro q hq hle
    exact h_step_6527 q hq ((prod_iff_of_ideal_finset_lem S h_step_39238 q (aux_sym_4786 q hq).1).mp hle)
  · intro p hp hpa
    obtain ⟨hnS, hpr, hpb⟩ := hpS p hp hpa
    have h_step_5122 := h_step_25068 p hp hnS
    refine ⟨h_step_5122, ?_⟩
    rw [← h_step_5732 ρ hρ p hpb hpr, ← hψ, hΘ ψ ρ hρ p hpb hpr,
      complex_eq_of_ideal_lem_3 hab ψ p hp h_step_5122]

end

end AuxNs288.AuxNs3937.AuxNs1215
