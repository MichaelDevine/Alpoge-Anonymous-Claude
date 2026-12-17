import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlace21
import Proofs.Galois.GaloisNumberFieldPlace26
import Proofs.Galois.GaloisNumberFieldPlaceIff4
import Proofs.Galois.GaloisNumberFieldPlace17
import Proofs.Galois.GaloisNumberFieldPlace39
import Proofs.Galois.GaloisNumberFieldPlaceLt2
import Proofs.Galois.GaloisNumberFieldPlaceLe6
import Proofs.Galois.GaloisNumberFieldPlace32

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma mem_of_ideal_lem_20 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (h_step_52933 : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ idealSubgroupDef K q 0 := by
  obtain ⟨t, htA, aux_sym_8012⟩ := Set.not_subset.mp hA
  have h_step_10031 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h_step_10031
  have h_step_26873 : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' h_step_26873
  have h_step_39948 : u ∉ q := by
    intro h_step_39948
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr h_step_39948)
    rcases (hq.mul_le).mp h1 with h | h
    · exact aux_sym_8012 ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [iff_of_ideal_lem_15 q 0 a]
  refine ⟨u, t, h_step_39948, aux_sym_8012, ?_, by simp⟩
  have h_step_37091 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ h_step_37091
  rw [hu', ← h_step_52933]
  ring

private lemma ideal_prod_eq_zero_of_prime_lem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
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

private lemma multiset_prod_eq_of_ideal_lem (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = idealFinsetMultisetDef S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold idealFinsetMultisetDef
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm

private lemma mem_of_ideal_finset_lem_3 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, aux_sym_5952, h_step_53014⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at aux_sym_5952
  have h_step_15218 : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J aux_sym_5952.1
  have h_step_19513 : J.IsMaximal := (Ideal.isPrime_of_prime h_step_15218).isMaximal h_step_15218.ne_zero
  rw [← h_step_19513.eq_of_le hq.ne_top h_step_53014]
  exact not_not.mp aux_sym_5952.2

private lemma le_of_ideal_lem_73 (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ aux_sym_199 K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (aux_sym_199 K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold aux_sym_199
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd

omit [NumberField K] in
private lemma of_ideal_lem_80 (aux_sym_10903 aux_sym_4960 Rx aux_sym_6256 sα sβ n1 m1 aux_sym_6544 aux_sym_1112 aux_sym_7888 aux_sym_4453 h_step_12009 h_step_21848 : Ideal (𝓞 K))
    (hrel : sα * aux_sym_7888 * aux_sym_10903 = sβ * aux_sym_4453 * aux_sym_4960) (h1 : n1 * aux_sym_7888 = m1 * h_step_12009) (h2 : aux_sym_6544 * aux_sym_4453 = aux_sym_1112 * h_step_21848) :
    aux_sym_10903 * Rx * sα * m1 * aux_sym_6544 * (aux_sym_6256 * h_step_12009) * (aux_sym_7888 * aux_sym_4453) =
      aux_sym_4960 * aux_sym_6256 * sβ * n1 * aux_sym_1112 * (Rx * h_step_21848) * (aux_sym_7888 * aux_sym_4453) := by
  calc aux_sym_10903 * Rx * sα * m1 * aux_sym_6544 * (aux_sym_6256 * h_step_12009) * (aux_sym_7888 * aux_sym_4453)
        = (sα * aux_sym_7888 * aux_sym_10903) * (aux_sym_6544 * aux_sym_4453) * (Rx * aux_sym_6256 * m1 * h_step_12009) := by ring
    _ = (sβ * aux_sym_4453 * aux_sym_4960) * (aux_sym_1112 * h_step_21848) * (Rx * aux_sym_6256 * m1 * h_step_12009) := by rw [hrel, h2]
    _ = (m1 * h_step_12009) * (sβ * aux_sym_4453 * aux_sym_4960 * aux_sym_1112 * h_step_21848 * Rx * aux_sym_6256) := by ring
    _ = (n1 * aux_sym_7888) * (sβ * aux_sym_4453 * aux_sym_4960 * aux_sym_1112 * h_step_21848 * Rx * aux_sym_6256) := by rw [h1]
    _ = aux_sym_4960 * aux_sym_6256 * sβ * n1 * aux_sym_1112 * (Rx * h_step_21848) * (aux_sym_7888 * aux_sym_4453) := by ring

theorem le_of_ideal_finset_lem_4 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : numberFieldIdealDef_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (idealSubgroupFinsetDef_3 K M (T ∪ aux_decl_429 K m) (aux_sym_199 K m) ⊔ idealSubgroupFinsetDef K (T ∪ aux_decl_429 K m)).index ≤
      idealCardDef_2 K M m := by
  classical
  have hS : aux_decl_429 K m ⊆ T ∪ aux_decl_429 K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := ideal_ne_zero_of_finset_lem (M := M) m hm (T ∪ aux_decl_429 K m) hS
  have hpos := lt_of_ideal_lem_3 (M := M) m hm
  have hfin : Finite (aux_sym_28.aux_sym_5508 K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [aux_sym_28.card_eq_lem_129]
    exact hpos.ne'
  have aux_sym_5181 : Φ.ker.index ≤ idealCardDef_2 K M m := by
    rw [Subgroup.index_ker, ← aux_sym_28.card_eq_lem_129]
    calc Nat.card Φ.range ≤ Nat.card (aux_sym_28.aux_sym_5508 K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (aux_sym_28.aux_sym_5508 K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have h_step_27971 : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices h_step_3455 : Φ.ker ≤ idealSubgroupFinsetDef_3 K M (T ∪ aux_decl_429 K m) (aux_sym_199 K m) ⊔ idealSubgroupFinsetDef K (T ∪ aux_decl_429 K m) from
    (Nat.le_of_dvd h_step_27971 (Subgroup.index_dvd_of_le h_step_3455)).trans aux_sym_5181
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have h_step_15471 : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have h_step_2748 : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) h_step_15471)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have h_step_32616 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) h_step_15471) := by
    rw [h_step_2748, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have h_step_22216 := congrArg Units.val h_step_32616
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, aux_sym_28.iff_of_ideal_lem_42] at h_step_22216
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := h_step_22216
  obtain ⟨aux_sym_4873, a₁, b₁, ha₁, hb₁, h_step_46070, h_step_25880, h_step_34825⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, h_step_54538, h_step_5176⟩ := hM B hB
  have aux_sym_1206 : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have aux_sym_6804 : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have h_step_26987 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := h_step_26987 a₁ b₁ A aux_sym_4873 h_step_25880
  have hN2 := h_step_26987 a₂ b₂ B JB h_step_54538
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := multiset_prod_eq_of_ideal_lem (T ∪ aux_decl_429 K m) _ hx'
  have aux_sym_3988 := multiset_prod_eq_of_ideal_lem (T ∪ aux_decl_429 K m) _ hy'
  obtain ⟨Rx, h_step_33415⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ aux_decl_429 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨aux_sym_6256, h_step_9160⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ aux_decl_429 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← h_step_33415] at hxs
  rw [← h_step_9160] at aux_sym_3988
  have h_step_42533 : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ aux_decl_429 K m :=
    fun q hq h => mem_of_ideal_finset_lem_3 _ _ q hq (h_step_33415 ▸ h)
  have h_step_1852 : ∀ q : Ideal (𝓞 K), q.IsPrime → aux_sym_6256 ≤ q → q ∈ T ∪ aux_decl_429 K m :=
    fun q hq h => mem_of_ideal_finset_lem_3 _ _ q hq (h_step_9160 ▸ h)
  have h_step_30042 : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (aux_sym_6256 * Ideal.relNorm (𝓞 K) aux_sym_4873) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ h_step_30042
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, aux_sym_3988]
    exact of_ideal_lem_80 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have h_step_28169 : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have h_step_23312 : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have h_step_54372 : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (h_step_54372 _ hb₁) (h_step_54372 _ ha₂)) (mul_ne_zero (h_step_54372 _ ha₁) (h_step_54372 _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [h_step_54372 _ ha₁, h_step_54372 _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← aux_sym_1206, ← aux_sym_1206, ← aux_sym_1206, ← aux_sym_1206]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ subgroupNormDef K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) h_step_23312 * (Units.mk0 (α : K) h_step_28169)⁻¹ * n⁻¹
  have aux_sym_2412 : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [aux_sym_2412]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [idealSubgroupFinsetDef_3, Subgroup.mem_inf]
    constructor
    · rw [aux_iff_lem_1741]
      intro v aux_sym_6589
      have h1 := hα.2.2 v aux_sym_6589
      have h2 := hβ.2.2 v aux_sym_6589
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := norm_lt_of_place_lem_2 v aux_sym_6589 _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := idealSubgroupDef K p (aux_sym_199 K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases aux_sym_6094 : p ∈ aux_decl_429 K m
      · refine le_sup_left (b := subgroupNormDef K M) ?_
        have h_step_10060 : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp aux_sym_6094
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p h_step_10060
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h_step_10060)
        have aux_sym_1068 := le_of_ideal_lem_73 m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [iff_of_ideal_lem_15 p (aux_sym_199 K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply aux_sym_1068
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h aux_sym_6094
        have h_step_5457 : aux_sym_199 K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => aux_sym_6094 (Multiset.mem_toFinset.mpr h))
        rw [h_step_5457]
        have h_step_15199 := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, h_step_15199.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h_step_15199 (RingOfIntegers.not_isField K)⟩
        refine (aux_iff_lem_250 (M := M) v _).mpr ?_
        have aux_sym_2720 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) h_step_23312 * (Units.mk0 (α : K) h_step_28169)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_step_28169
        have h_step_9443 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_step_23312
        rw [aux_sym_2720, FractionalIdeal.count_mul K v h_step_9443 (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have h_step_54585 : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have h_step_30259 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((idealFinsetMultisetDef (T ∪ aux_decl_429 K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (ne_of_ideal_finset_lem_2 m hm _ hS _ hx').1
        have h_step_52055 : ((idealFinsetMultisetDef (T ∪ aux_decl_429 K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (ne_of_ideal_finset_lem_2 m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα h_step_54585) hcx,
          FractionalIdeal.count_mul K v hsα h_step_54585,
          FractionalIdeal.count_mul K v (mul_ne_zero h_step_9443 h_step_30259) h_step_52055,
          FractionalIdeal.count_mul K v h_step_9443 h_step_30259] at hc
        have aux_sym_6647 : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((idealFinsetMultisetDef (T ∪ aux_decl_429 K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply ideal_prod_eq_zero_of_prime_lem
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [aux_sym_6647, aux_sym_6647] at hc
        have h_step_8017 := ideal_lem_32 (M := M) v A hA
        have h_step_33835 := ideal_lem_32 (M := M) v B hB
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
        exact dvd_sub h_step_8017 h_step_33835
  · rw [idealSubgroupFinsetDef, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨h_step_43181, h_step_32101⟩
    refine mem_of_ideal_lem_20 q h_step_43181.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (aux_sym_6804 _ ha₁)) (aux_sym_6804 _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h_step_15471 h_step_23312)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (h_step_43181.isPrime.mul_le).mp h with h | h
      · exact h_step_32101 (h_step_1852 q h_step_43181.isPrime h)
      · obtain ⟨Q, hQ, h_step_23533, hQq⟩ := ideal_le_lem_45 aux_sym_4873 h_step_46070 q h_step_43181.isPrime h
        exact h_step_32101 (Finset.mem_union_left _ (hQq ▸ h_step_34825 Q hQ h_step_23533))
    · intro h
      rcases (h_step_43181.isPrime.mul_le).mp h with h | h
      · exact h_step_32101 (h_step_42533 q h_step_43181.isPrime h)
      · obtain ⟨Q, hQ, h_step_23533, hQq⟩ := ideal_le_lem_45 JB hJB q h_step_43181.isPrime h
        exact h_step_32101 (Finset.mem_union_left _ (hQq ▸ h_step_5176 Q hQ h_step_23533))

end AuxNs5869

end AuxNs3766

end AuxNs288
