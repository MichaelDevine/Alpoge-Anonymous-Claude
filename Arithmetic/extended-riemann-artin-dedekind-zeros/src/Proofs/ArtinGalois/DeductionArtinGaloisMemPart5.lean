import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionIdealCoprimeIdeal
import Proofs.ArtinGalois.DeductionCardLeMvpoly
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2
import Proofs.ArtinGalois.DeductionIdeal70
import Proofs.ArtinGalois.DeductionArtinGaloisFinite
import Proofs.ArtinGalois.DeductionArtinGaloisLt
import Proofs.ArtinGalois.DeductionIdealLePrime
import Proofs.ArtinGalois.DeductionIdealDvdPrime

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma artin_galois_mem_of_ideal_prime_lem_10 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (h_step_hyp_59836 : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ IsAbsIdealExistsPred K q 0 := by
  obtain ⟨t, htA, polynomial_rings_le_lem_1402⟩ := Set.not_subset.mp hA
  have h_step_hyp_11428 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h_step_hyp_11428
  have h_mem_hyp_2074 : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' h_mem_hyp_2074
  have h_mem_hyp_3092 : u ∉ q := by
    intro h_mem_hyp_3092
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr h_mem_hyp_3092)
    rcases (hq.mul_le).mp h1 with h | h
    · exact polynomial_rings_le_lem_1402 ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [artin_galois_mem_of_ideal_prime_lem_12 q 0 a]
  refine ⟨u, t, h_mem_hyp_3092, polynomial_rings_le_lem_1402, ?_, by simp⟩
  have h_step_hyp_42054 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ h_step_hyp_42054
  rw [hu', ← h_step_hyp_59836]
  ring

private lemma ideal_eq_zero_of_prime_spectrum_lem_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw

private lemma artin_galois_eq_of_ideal_lem_58 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = idealCoprimeIdealDef S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold idealCoprimeIdealDef
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm

private lemma artin_galois_mem_of_ideal_prime_lem_8 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, matrix_eq_zero_lem_168, h_le_hyp_14648⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at matrix_eq_zero_lem_168
  have h_step_hyp_17242 : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J matrix_eq_zero_lem_168.1
  have h_ideal_le_hyp_4 : J.IsMaximal := (Ideal.isPrime_of_prime h_step_hyp_17242).isMaximal h_step_hyp_17242.ne_zero
  rw [← h_ideal_le_hyp_4.eq_of_le hq.ne_top h_le_hyp_14648]
  exact not_not.mp matrix_eq_zero_lem_168.2

private lemma ideal_le_lem_102 (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ sumDef_10 K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (sumDef_10 K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold sumDef_10
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd

omit [NumberField K] in
private lemma artin_galois_eq_of_ideal_lem_56 (matrixLinearDef_1608 IsMatrixSumEqPred2 Rx TensorLiouvilleNs130 sα sβ n1 m1 polynomial_rings_not_lem_24 log_sum_prod_exists_lem CombinatoricsGraphGenNs ConvexMeasureNs918 h_step_hyp_13616 h_ideal_hyp_66 : Ideal (𝓞 K))
    (hrel : sα * CombinatoricsGraphGenNs * matrixLinearDef_1608 = sβ * ConvexMeasureNs918 * IsMatrixSumEqPred2) (h1 : n1 * CombinatoricsGraphGenNs = m1 * h_step_hyp_13616) (h2 : polynomial_rings_not_lem_24 * ConvexMeasureNs918 = log_sum_prod_exists_lem * h_ideal_hyp_66) :
    matrixLinearDef_1608 * Rx * sα * m1 * polynomial_rings_not_lem_24 * (TensorLiouvilleNs130 * h_step_hyp_13616) * (CombinatoricsGraphGenNs * ConvexMeasureNs918) =
      IsMatrixSumEqPred2 * TensorLiouvilleNs130 * sβ * n1 * log_sum_prod_exists_lem * (Rx * h_ideal_hyp_66) * (CombinatoricsGraphGenNs * ConvexMeasureNs918) := by
  calc matrixLinearDef_1608 * Rx * sα * m1 * polynomial_rings_not_lem_24 * (TensorLiouvilleNs130 * h_step_hyp_13616) * (CombinatoricsGraphGenNs * ConvexMeasureNs918)
        = (sα * CombinatoricsGraphGenNs * matrixLinearDef_1608) * (polynomial_rings_not_lem_24 * ConvexMeasureNs918) * (Rx * TensorLiouvilleNs130 * m1 * h_step_hyp_13616) := by ring
    _ = (sβ * ConvexMeasureNs918 * IsMatrixSumEqPred2) * (log_sum_prod_exists_lem * h_ideal_hyp_66) * (Rx * TensorLiouvilleNs130 * m1 * h_step_hyp_13616) := by rw [hrel, h2]
    _ = (m1 * h_step_hyp_13616) * (sβ * ConvexMeasureNs918 * IsMatrixSumEqPred2 * log_sum_prod_exists_lem * h_ideal_hyp_66 * Rx * TensorLiouvilleNs130) := by ring
    _ = (n1 * CombinatoricsGraphGenNs) * (sβ * ConvexMeasureNs918 * IsMatrixSumEqPred2 * log_sum_prod_exists_lem * h_ideal_hyp_66 * Rx * TensorLiouvilleNs130) := by rw [h1]
    _ = IsMatrixSumEqPred2 * TensorLiouvilleNs130 * sβ * n1 * log_sum_prod_exists_lem * (Rx * h_ideal_hyp_66) * (CombinatoricsGraphGenNs * ConvexMeasureNs918) := by ring

theorem artin_galois_le_of_ideal_lem_2 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : IsIdealIdealExistsPred12 M fun Q => Q.under (𝓞 K) ∈ T) :
    (idealIdealDef_20 K M (T ∪ coreArithmeticDef_100 K m) (sumDef_10 K m) ⊔ idealIdealDef_4 K (T ∪ coreArithmeticDef_100 K m)).index ≤
      cardIdealDef_2 K M m := by
  classical
  have hS : coreArithmeticDef_100 K m ⊆ T ∪ coreArithmeticDef_100 K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := ideal_ne_zero_lem_12 (M := M) m hm (T ∪ coreArithmeticDef_100 K m) hS
  have hpos := artin_galois_lt_of_ideal_lem (M := M) m hm
  have hfin : Finite (WittSubspaceNs4.IdealCoprimeStruct K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [WittSubspaceNs4.card_eq_lem_450]
    exact hpos.ne'
  have det_exists_lem_30 : Φ.ker.index ≤ cardIdealDef_2 K M m := by
    rw [Subgroup.index_ker, ← WittSubspaceNs4.card_eq_lem_450]
    calc Nat.card Φ.range ≤ Nat.card (WittSubspaceNs4.IdealCoprimeStruct K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (WittSubspaceNs4.IdealCoprimeStruct K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have h_lt_hyp_1124 : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices h_step_hyp_3924 : Φ.ker ≤ idealIdealDef_20 K M (T ∪ coreArithmeticDef_100 K m) (sumDef_10 K m) ⊔ idealIdealDef_4 K (T ∪ coreArithmeticDef_100 K m) from
    (Nat.le_of_dvd h_lt_hyp_1124 (Subgroup.index_dvd_of_le h_step_hyp_3924)).trans det_exists_lem_30
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have h_step_hyp_17542 : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have h_step_hyp_3176 : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) h_step_hyp_17542)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have h_step_hyp_36944 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) h_step_hyp_17542) := by
    rw [h_step_hyp_3176, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have h_mem_hyp_1784 := congrArg Units.val h_step_hyp_36944
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, WittSubspaceNs4.artin_galois_prop_of_ideal_coprime_lem_6] at h_mem_hyp_1784
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := h_mem_hyp_1784
  obtain ⟨prop_fld_1008, a₁, b₁, ha₁, hb₁, h_mem_hyp_3576, h_sum_mem_hyp_72, h_step_hyp_39416⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, h_eq_hyp_9552, h_step_hyp_5904⟩ := hM B hB
  have val_fld_532 : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have val_fld_4070 : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have h_step_hyp_30580 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := h_step_hyp_30580 a₁ b₁ A prop_fld_1008 h_sum_mem_hyp_72
  have hN2 := h_step_hyp_30580 a₂ b₂ B JB h_eq_hyp_9552
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := artin_galois_eq_of_ideal_lem_58 (T ∪ coreArithmeticDef_100 K m) _ hx'
  have core_arithmetic_eq_lem_9086 := artin_galois_eq_of_ideal_lem_58 (T ∪ coreArithmeticDef_100 K m) _ hy'
  obtain ⟨Rx, h_step_hyp_37832⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ coreArithmeticDef_100 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨TensorLiouvilleNs130, h_le_hyp_2508⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ coreArithmeticDef_100 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← h_step_hyp_37832] at hxs
  rw [← h_le_hyp_2508] at core_arithmetic_eq_lem_9086
  have h_step_hyp_48076 : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ coreArithmeticDef_100 K m :=
    fun q hq h => artin_galois_mem_of_ideal_prime_lem_8 _ _ q hq (h_step_hyp_37832 ▸ h)
  have h_step_hyp_2150 : ∀ q : Ideal (𝓞 K), q.IsPrime → TensorLiouvilleNs130 ≤ q → q ∈ T ∪ coreArithmeticDef_100 K m :=
    fun q hq h => artin_galois_mem_of_ideal_prime_lem_8 _ _ q hq (h_le_hyp_2508 ▸ h)
  have h_ideal_hyp_82 : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (TensorLiouvilleNs130 * Ideal.relNorm (𝓞 K) prop_fld_1008) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ h_ideal_hyp_82
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, core_arithmetic_eq_lem_9086]
    exact artin_galois_eq_of_ideal_lem_56 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have h_step_hyp_31946 : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have h_deg_le_hyp_2 : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have h_eq_hyp_9530 : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (h_eq_hyp_9530 _ hb₁) (h_eq_hyp_9530 _ ha₂)) (mul_ne_zero (h_eq_hyp_9530 _ ha₁) (h_eq_hyp_9530 _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [h_eq_hyp_9530 _ ha₁, h_eq_hyp_9530 _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← val_fld_532, ← val_fld_532, ← val_fld_532, ← val_fld_532]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ idealDef_238 K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) h_deg_le_hyp_2 * (Units.mk0 (α : K) h_step_hyp_31946)⁻¹ * n⁻¹
  have artin_galois_ne_zero_lem_154 : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [artin_galois_ne_zero_lem_154]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [idealIdealDef_20, Subgroup.mem_inf]
    constructor
    · rw [artin_galois_iff_lem_720]
      intro v core_arithmetic_eq_lem_15176
      have h1 := hα.2.2 v core_arithmetic_eq_lem_15176
      have h2 := hβ.2.2 v core_arithmetic_eq_lem_15176
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := artin_galois_lt_of_inf_place_lem_2 v core_arithmetic_eq_lem_15176 _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := IsAbsIdealExistsPred K p (sumDef_10 K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases matrix_linear_eq_lem_7668 : p ∈ coreArithmeticDef_100 K m
      · refine le_sup_left (b := idealDef_238 K M) ?_
        have h_mem_hyp_816 : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp matrix_linear_eq_lem_7668
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p h_mem_hyp_816
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h_mem_hyp_816)
        have artin_galois_eq_lem_782 := ideal_le_lem_102 m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [artin_galois_mem_of_ideal_prime_lem_12 p (sumDef_10 K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply artin_galois_eq_lem_782
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h matrix_linear_eq_lem_7668
        have h_step_hyp_6248 : sumDef_10 K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => matrix_linear_eq_lem_7668 (Multiset.mem_toFinset.mpr h))
        rw [h_step_hyp_6248]
        have h_step_hyp_17222 := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, h_step_hyp_17222.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h_step_hyp_17222 (RingOfIntegers.not_isField K)⟩
        refine (ideal_iff_of_prime_spectrum_lem (M := M) v _).mpr ?_
        have mvpoly_poly_submodule_exists_lem_6 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) h_deg_le_hyp_2 * (Units.mk0 (α : K) h_step_hyp_31946)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_step_hyp_31946
        have h_supp_hyp_2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_deg_le_hyp_2
        rw [mvpoly_poly_submodule_exists_lem_6, FractionalIdeal.count_mul K v h_supp_hyp_2 (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have h_step_hyp_61688 : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have h_eq_hyp_5226 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((idealCoprimeIdealDef (T ∪ coreArithmeticDef_100 K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (coprime_ne_of_ideal_lem_2 m hm _ hS _ hx').1
        have h_mem_hyp_4048 : ((idealCoprimeIdealDef (T ∪ coreArithmeticDef_100 K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (coprime_ne_of_ideal_lem_2 m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα h_step_hyp_61688) hcx,
          FractionalIdeal.count_mul K v hsα h_step_hyp_61688,
          FractionalIdeal.count_mul K v (mul_ne_zero h_supp_hyp_2 h_eq_hyp_5226) h_mem_hyp_4048,
          FractionalIdeal.count_mul K v h_supp_hyp_2 h_eq_hyp_5226] at hc
        have witt_subspace_eq_zero_lem_174 : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((idealCoprimeIdealDef (T ∪ coreArithmeticDef_100 K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply ideal_eq_zero_of_prime_spectrum_lem_2
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [witt_subspace_eq_zero_lem_174, witt_subspace_eq_zero_lem_174] at hc
        have h_sum_le_hyp_20 := ideal_dvd_of_prime_spectrum_lem_8 (M := M) v A hA
        have h_step_hyp_38314 := ideal_dvd_of_prime_spectrum_lem_8 (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub h_sum_le_hyp_20 h_step_hyp_38314
  · rw [idealIdealDef_4, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨h_step_hyp_48790, h_mem_hyp_2486⟩
    refine artin_galois_mem_of_ideal_prime_lem_10 q h_step_hyp_48790.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (val_fld_4070 _ ha₁)) (val_fld_4070 _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h_step_hyp_17542 h_deg_le_hyp_2)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (h_step_hyp_48790.isPrime.mul_le).mp h with h | h
      · exact h_mem_hyp_2486 (h_step_hyp_2150 q h_step_hyp_48790.isPrime h)
      · obtain ⟨Q, hQ, h_le_hyp_6572, hQq⟩ := ideal_le_of_prime_lem_8 prop_fld_1008 h_mem_hyp_3576 q h_step_hyp_48790.isPrime h
        exact h_mem_hyp_2486 (Finset.mem_union_left _ (hQq ▸ h_step_hyp_39416 Q hQ h_le_hyp_6572))
    · intro h
      rcases (h_step_hyp_48790.isPrime.mul_le).mp h with h | h
      · exact h_mem_hyp_2486 (h_step_hyp_48076 q h_step_hyp_48790.isPrime h)
      · obtain ⟨Q, hQ, h_le_hyp_6572, hQq⟩ := ideal_le_of_prime_lem_8 JB hJB q h_step_hyp_48790.isPrime h
        exact h_mem_hyp_2486 (Finset.mem_union_left _ (hQq ▸ h_step_hyp_5904 Q hQ h_le_hyp_6572))

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
