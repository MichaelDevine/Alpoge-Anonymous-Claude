import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart4
import Proofs.WittSubspace.CoreArithmeticNs640IdealLe66
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceLe
import Proofs.WittSubspace.CoreArithmeticNs640IdealNormIdeal
import Proofs.WittSubspace.CoreArithmeticNs640ProdLeIdeal
import Proofs.WittSubspace.CoreArithmeticNs640IdealNormIdealPart2
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceEqPart2
import Proofs.PolynomialRings.CoreArithmeticNs640IdealNe10
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceInf
import Proofs.ArtinGalois.CoreArithmeticNs640GaloisStruct20
import Proofs.ArtinGalois.CoreArithmeticNs640ArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs640ArtinGaloisNot
import Proofs.ArtinGalois.CoreArithmeticNs640ArtinGaloisEqPart3
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceMem
import Proofs.PolynomialRings.CoreArithmeticNs640AuxPolynomialRingsLe
import Proofs.ArtinGalois.CoreArithmeticNs640ArtinGaloisEqPart2
import Proofs.WittSubspace.CoreArithmeticNs640SurjInjCard
import Proofs.CoreArithmetic.CoreArithmeticNs640CoreArithmeticNe
import Proofs.ArtinGalois.CoreArithmeticNs640IdealEq190
import Proofs.CoreArithmetic.CoreArithmeticNs640CardLe98

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem prime_spectrum_ideal_ne_lem (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

omit [NumberField K] in
private theorem prod_iff_of_ideal_lem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (q : Ideal (𝓞 K)) (hq : q.IsMaximal) : (∏ p ∈ S, p) ≤ q ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_le hq.isPrime).mp h
    rwa [← (hS p hp).eq_of_le hq.ne_top hpq]
  · intro h
    exact (Ideal.IsPrime.prod_le hq.isPrime).mpr ⟨q, h, le_rfl⟩

private theorem prod_ne_of_ideal_lem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    (∏ p ∈ S, p) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  rw [Ideal.zero_eq_bot]
  exact prime_spectrum_ideal_ne_lem p (hS p hp)

private theorem card_le_of_ideal_finrank_lem {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSn : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S)
    (hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K) (k : ℕ)
    (hk : ∀ p ∈ S, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (idealDef_82 K n ⊔ idealIdealDef_50 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := by
  calc (idealDef_82 K n ⊔ idealIdealDef_50 K S k).index
      ≤ ∏ p ∈ S, (idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k).index := prod_le_of_ideal_lem_4 n S hS k
    _ ≤ ∏ p ∈ S, n ^ 2 * Ideal.absNorm p ^ ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p :=
        Finset.prod_le_prod fun p hp => (ideal_norm_ideal_ne_zero_lem_8 hn hζ p (hS p hp) k (hk p hp)).2
    _ = n ^ (2 * (S.card + nrComplexPlaces K)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ideal_norm_ideal_finrank_mem_lem_4 n hn.ne' S hS hSn,
          hrank, ← pow_mul, ← pow_add, mul_add]

theorem GaloisIdealIdealStruct {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : ZetaLSeriesNs6 K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1)
    (MatrixLinearNs2180 : Finset (Ideal (𝓞 K)))
    (val_fld_2864 : ∀ q ∈ MatrixLinearNs2180, q.IsMaximal ∧ (n : 𝓞 K) ∉ q ∧ ¬ c.modulus ≤ q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        (∀ q ∈ MatrixLinearNs2180, ¬ a ≤ q) ∧ ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p ∧ c.toFun p = ψ (ArtinGaloisNs1706.convexMeasureDef_12 K L p) := by
  classical
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have hcx : ∀ v : InfinitePlace K, v.IsComplex := witt_subspace_prop_of_inf_place_lem_4 hn hζ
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
  obtain ⟨S, h_step_hyp_44422, h_step_hyp_57186, hSn, h_le_hyp_1740, polynomial_rings_eq_lem_148⟩ := ideal_le_lem_66 c.modulus c.val_fld_6644 n (by omega) MatrixLinearNs2180
    (fun q hq => ⟨(val_fld_2864 q hq).2.1, (val_fld_2864 q hq).2.2⟩)
  obtain ⟨k₁, h_step_hyp_18956⟩ : ∃ k₁, k₁ = 1 + 2 * ∑ p ∈ S, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p :=
    ⟨_, rfl⟩
  have hk₁ : ∀ k, k₁ ≤ k → ∀ p ∈ S, 2 * ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p < k := by
    intro k hk p hp
    have := Finset.single_le_sum (f := fun p => ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hsub : ∀ k, k₁ ≤ k → (idealDef_82 K n ⊔ idealIdealDef_50 K S k).subgroupOf (ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S) =
      (idealDef_82 K n).subgroupOf (ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S) := by
    intro k hk
    have hC := witt_subspace_le_of_ideal_lem_2 hn hζ S h_step_hyp_44422 polynomial_rings_eq_lem_148 hSn k (hk₁ k hk)
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun h => hC (Subgroup.mem_inf.mpr ⟨x.2, h⟩), fun h => Subgroup.mem_sup_left h⟩
  have h_step_hyp_39146 : ∀ k, k₁ ≤ k → (idealDef_82 K n ⊔ idealIdealDef_50 K S k).index ≠ 0 := fun k hk =>
    core_arithmetic_ne_zero_of_ideal_lem core_arithmetic_le_lem_1142 hζ S h_step_hyp_44422 k (fun p hp => by have := hk₁ k hk p hp; omega)
  have h_le_hyp_196 : ∀ k, k₁ ≤ k →
      (idealDef_82 K n ⊔ idealIdealDef_50 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := fun k hk =>
    card_le_of_ideal_finrank_lem core_arithmetic_le_lem_1142 hζ S h_step_hyp_44422 hSn hrank k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hsplit : ∀ k, k₁ ≤ k → (idealIdealDef_18 K n S k).index *
      ((idealDef_82 K n).subgroupOf (ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S)).index =
        (idealDef_82 K n ⊔ idealIdealDef_50 K S k).index := by
    intro k hk
    rw [← hsub k hk]
    exact witt_subspace_eq_lem_1638 _ _
  have hfin : ((idealDef_82 K n).subgroupOf (ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S)).index ≠ 0 := by
    intro h0
    have h := hsplit k₁ le_rfl
    rw [h0, mul_zero] at h
    exact h_step_hyp_39146 k₁ le_rfl h.symm
  obtain ⟨F, h_card_le_hyp_56, h_step_hyp_61286, h_step_hyp_5102⟩ := card_le_of_ideal_lem hn hζ S h_step_hyp_44422
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : n ^ (S.card + nrComplexPlaces K) ≤
      ((idealDef_82 K n).subgroupOf (ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S)).index :=
    h_card_le_hyp_56.trans (card_le_lem_98 _ _ hfin F h_step_hyp_61286 h_step_hyp_5102)
  obtain ⟨G₀, h_step_hyp_5432, h_step_hyp_49674⟩ :=
    card_mem_lem_58 (idealDef_82 K n) (ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S) hfin
  obtain ⟨L, fL, idealDef_218, h_step_hyp_33928, h_step_hyp_17518, h_step_hyp_15640⟩ := GaloisStruct20 core_arithmetic_le_lem_1142 hζ G₀
  obtain ⟨hab, deriv_coeff_nat_deg_le_lem_6⟩ := artin_galois_eq_of_galois_lem_8 core_arithmetic_le_lem_1142 hζ h_step_hyp_15640
  have h_step_hyp_28364 : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ S → ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p := by
    intro p hp hpS
    refine artin_galois_not_of_galois_ideal_lem_2 core_arithmetic_le_lem_1142 hζ h_step_hyp_15640 p hp (fun h => hpS (hSn p hp h)) ?_
    intro u hu
    have := h_step_hyp_5432 u hu
    simp only [ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4, Subgroup.mem_iInf] at this
    exact this p ⟨hp, hpS⟩
  have IsPolyCoeffNatDegLePred6 : n ^ (S.card + nrComplexPlaces K) ≤ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank]
    refine polynomial_rings_le_of_mvpoly_poly_lem_152.trans ?_
    rw [← h_step_hyp_49674]
    exact finrank_card_le_of_galois_ideal_lem core_arithmetic_le_lem_1142 hζ h_step_hyp_15640
  have h_step_hyp_12244 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p : Ideal (𝓞 K), p.IsMaximal →
      (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus ≤ p → p ∈ S := by
    intro χ p hp hle
    by_contra hpS
    exact h_step_hyp_28364 p hp hpS (artin_galois_prop_of_ideal_lem_16 hab χ p hp hle)
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + ∑ p ∈ S, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K c.modulus p +
      ∑ p ∈ S, ∑ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus p :=
    ⟨_, rfl⟩
  have h_le_hyp_6552 : k₁ ≤ k := by omega
  have h_cont_hyp_248 : ∀ p ∈ S, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K c.modulus p ≤ k := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K c.modulus p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have h_step_hyp_28874 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p ∈ S,
      ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus p ≤ k := by
    intro χ p hp
    have hχ : χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L := by simp [ArtinGaloisNs2122.card_sum_dvd_lem]
    have h1 := Finset.single_le_sum
      (f := fun χ => ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus p)
      (fun _ _ => Nat.zero_le _) hχ
    have h2 := Finset.single_le_sum (f := fun p => ∑ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L,
      ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).modulus p) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨ρ, hρ, -⟩ := zmod_le_lem_62 n S k h_step_hyp_44422 polynomial_rings_eq_lem_148
  have h_step_hyp_48448 : (idealIdealDef_18 K n S k).index ≠ 0 := by
    intro h0
    have h := hsplit k h_le_hyp_6552
    rw [h0, zero_mul] at h
    exact h_step_hyp_39146 k h_le_hyp_6552 h.symm
  have h_mem_hyp_1032 : (idealIdealDef_18 K n S k).index ≤ n ^ (S.card + nrComplexPlaces K) := by
    have h := hsplit k h_le_hyp_6552
    have h2 := h_le_hyp_196 k h_le_hyp_6552
    have hpos : 0 < n ^ (S.card + nrComplexPlaces K) := pow_pos core_arithmetic_le_lem_1142 _
    have h3 : (idealIdealDef_18 K n S k).index * n ^ (S.card + nrComplexPlaces K) ≤
        n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
      calc (idealIdealDef_18 K n S k).index * n ^ (S.card + nrComplexPlaces K)
          ≤ (idealIdealDef_18 K n S k).index * ((idealDef_82 K n).subgroupOf (ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S)).index :=
            Nat.mul_le_mul_left _ polynomial_rings_le_of_mvpoly_poly_lem_152
        _ = (idealDef_82 K n ⊔ idealIdealDef_50 K S k).index := h
        _ ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := h2
        _ = n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
            rw [← pow_add, two_mul]
    exact Nat.le_of_mul_le_mul_right h3 hpos
  have : Finite (Kˣ ⧸ idealIdealDef_18 K n S k) := Nat.finite_of_card_ne_zero h_step_hyp_48448
  have h_card_hyp_24 : Nat.card (Kˣ ⧸ idealIdealDef_18 K n S k) ≤ Nat.card Gal(L/K) := h_mem_hyp_1032.trans IsPolyCoeffNatDegLePred6
  obtain ⟨h_step_hyp_11416, h_cont_hyp_32⟩ := core_arithmetic_eq_of_ideal_prime_lem_2 n S k h_step_hyp_44422 polynomial_rings_eq_lem_148 c (hemp _) h_step_hyp_57186 h_cont_hyp_248 hc
  have hΘ : ∀ χ : Gal(L/K) →* ℂˣ, ∃ θ : Kˣ ⧸ idealIdealDef_18 K n S k →* ℂˣ,
      ∀ ρ' : Ideal (𝓞 K) → Kˣ ⧸ idealIdealDef_18 K n S k, IsIdealPropPred2 K n S k ρ' → ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        IsIdealIdealLePred2 K S I → (θ (ρ' I) : ℂ) = (ArtinGaloisNs2122.artinGaloisDef_146 core_arithmetic_eq_lem_8202 χ).toFun I :=
    fun χ => core_arithmetic_eq_of_ideal_prime_lem_2 n S k h_step_hyp_44422 polynomial_rings_eq_lem_148 _ (hemp _) (h_step_hyp_12244 χ) (h_step_hyp_28874 χ)
      (fun I hI hcop => artin_galois_eq_of_ideal_coprime_lem deriv_coeff_nat_deg_le_lem_6 χ I hI hcop)
  choose Θ hΘ using hΘ
  have hpS : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (∏ q ∈ S, q) ≤ p →
      p ∉ S ∧ IsIdealIdealLePred2 K S p ∧ p ≠ ⊥ := by
    intro p hp hpa
    have hnS : p ∉ S := fun h => hpa ((prod_iff_of_ideal_lem S h_step_hyp_44422 p hp).mpr h)
    refine ⟨hnS, fun q hq hle => hnS ?_, prime_spectrum_ideal_ne_lem p hp⟩
    rwa [hp.eq_of_le (h_step_hyp_44422 q hq).ne_top hle]
  have hinj : Function.Injective Θ := by
    intro χ χ' hχ
    refine artin_galois_eq_of_galois_ideal_lem hab χ χ' (∏ q ∈ S, q) (prod_ne_of_ideal_lem S h_step_hyp_44422) ?_
    intro p hp hpa h_sum_eq_zero_hyp
    obtain ⟨-, hpr, hpb⟩ := hpS p hp hpa
    apply Units.ext
    rw [← artin_galois_eq_of_ideal_lem_38 hab χ p hp h_sum_eq_zero_hyp,
      ← artin_galois_eq_of_ideal_lem_38 hab χ' p hp h_sum_eq_zero_hyp, ← hΘ χ ρ hρ p hpb hpr,
      ← hΘ χ' ρ hρ p hpb hpr, hχ]
  obtain ⟨ψ, hψ⟩ := surj_prop_of_inj_card_lem hab Θ hinj h_card_hyp_24 h_step_hyp_11416
  refine ⟨L, fL, idealDef_218, h_step_hyp_33928, h_step_hyp_17518, hab, ψ, ∏ q ∈ S, q, prod_ne_of_ideal_lem S h_step_hyp_44422, ?_, ?_⟩
  · intro q hq hle
    exact h_le_hyp_1740 q hq ((prod_iff_of_ideal_lem S h_step_hyp_44422 q (val_fld_2864 q hq).1).mp hle)
  · intro p hp hpa
    obtain ⟨hnS, hpr, hpb⟩ := hpS p hp hpa
    have h_sum_eq_zero_hyp := h_step_hyp_28364 p hp hnS
    refine ⟨h_sum_eq_zero_hyp, ?_⟩
    rw [← h_cont_hyp_32 ρ hρ p hpb hpr, ← hψ, hΘ ψ ρ hρ p hpb hpr,
      artin_galois_eq_of_ideal_lem_38 hab ψ p hp h_sum_eq_zero_hyp]

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
