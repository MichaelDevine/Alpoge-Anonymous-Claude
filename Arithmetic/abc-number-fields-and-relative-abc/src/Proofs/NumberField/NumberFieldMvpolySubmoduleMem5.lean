import Proofs.NumberField.NumberFieldPlaceMvpoly146
import Proofs.Measure.MeasureNumberFieldPlaceDefs
import Proofs.NumberField.NumberFieldPlaceTraceLe6
import Proofs.NumberField.NumberFieldPlaceMatrixLe63
import Proofs.NumberField.NumberFieldMatrixFinrankEq30
import Proofs.NumberField.NumberFieldPlaceFinrankLe88
import Proofs.NumberField.NumberFieldPlaceMatrix60
import Proofs.NumberField.NumberFieldPlaceFinrankLe87
import Proofs.NumberField.NumberFieldMatrixTrace6
import Proofs.NumberField.NumberFieldTraceFinrankLe3
import Proofs.NumberField.NumberFieldMvpolyRingHomEqZero2
import Proofs.NumberField.NumberFieldMvpolyFinrank135
import Proofs.NumberField.NumberFieldMvpolyPolyMem5
import Proofs.NumberField.NumberFieldMvpolySubmodule9
import Proofs.NumberField.NumberFieldMvpolyMatrix111
import Proofs.NumberField.NumberFieldPlaceMvpolyLe83
import Proofs.NumberField.NumberFieldMvpolyTraceEq2
import Proofs.NumberField.NumberFieldPlaceMvpolyLe81
import Proofs.NumberField.NumberFieldPlaceDerivationEqZero4
import Proofs.NumberField.NumberFieldPlaceMvpolyEq38
import Proofs.NumberField.NumberFieldPlaceMvpolyEqZero8
import Proofs.NumberField.NumberFieldMvpolyIdeal5
import Proofs.MvPolynomial.MvpolyIdealFinset7
import Proofs.NumberField.NumberFieldMvpolyRingHomEq9
import Proofs.NumberField.NumberFieldMvpolyFinrank132
import Proofs.NumberField.NumberFieldMvpolyMatrix112
import Proofs.NumberField.NumberFieldPlaceFinrankEq43
import Proofs.Measure.MeasureNumberFieldPlaceLe4

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField MvPolynomial

private theorem ideal_mem_lem_37 {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (aux_sym_8036 : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have h_step_26873 : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have h_step_16759 : t ∉ I := fun h ↦ ht (hIM h)
  have h_step_17681 : π ∉ I := by
    intro h
    refine aux_sym_8036 (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left h_step_16759
  have h_step_56129 : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (h_step_56129 i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := h_step_26873 π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have h_step_31846 : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, h_step_31846, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have h_step_48946 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right h_step_17681
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! aux_sym_3246
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (aux_sym_3246 i)
    exact ht (by simpa using M.add_mem (hIM h_step_48946) hs)
  have h_step_9107 : g j ∉ I := by
    intro h_step_13974
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ h_step_13974) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact h_step_17681 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with aux_sym_5952
  have h_step_2215 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [aux_sym_5952, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have aux_sym_4050 : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := h_step_26873 P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_step_2215 i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have aux_sym_8526 : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [aux_sym_8526]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_step_2215 i)))
      exact (hI.mem_or_mem this).resolve_right h_step_9107
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have h_step_52733 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, h_step_40337⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv aux_sym_4050
    have h_step_24246 : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * h_step_40337 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [h_step_24246]
    exact add_mem (Submodule.smul_mem_smul (h_step_56129 j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', h_step_46824, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N h_step_52733 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' h_step_46824
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0

private theorem eq_of_ideal_lem_87 {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, h_step_44567⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply h_step_44567
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm

private theorem aeval_eq_of_finset_lem_4 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    aux_sym_42 s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [aux_sym_42, auxDef_10582, map_sum, map_prod]

theorem aux_lem_2866 : auxDef_1237 := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with h_step_6776
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (aeval_eq_of_finset_lem_4 s c).symm.trans hc⟩
  have hrel : aux_decl_31 s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have h_step_15199 : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at h_step_15199
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 h_step_15199)
  have aux_sym_8036 : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have aux_sym_5181 : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, h_step_44009⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq h_step_44009
  obtain ⟨π, hπ, a, ha, hloc⟩ := eq_of_ideal_lem_87 hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine ideal_mem_lem_37 hM hle aux_sym_8036 g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩

end aux_sym_5167.aux_sym_10058

end

namespace aux_sym_5167.aux_sym_10058

open Finset

private lemma aux_iff_lem_541 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ aux_decl_961 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [aux_decl_961, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma aux_le_lem_438 {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma aux_lt_lem_432 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def aux_sym_9534 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma aux_lt_lem_878 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ aux_decl_961 r m)
    (hν : ν ∈ aux_decl_961 r m) (h : AuxStruct306 i₁ i₂ ν μ) : aux_sym_9534 m i₁ i₂ ν < aux_sym_9534 m i₁ i₂ μ := by
  have hμm := (aux_iff_lem_541.1 hμ).2
  have h_step_18455 := (aux_iff_lem_541.1 hν).2
  have hμ₁ := aux_le_lem_438 μ i₁
  have hμ₂ := aux_le_lem_438 μ i₂
  have hν₁ := aux_le_lem_438 ν i₁
  have hν₂ := aux_le_lem_438 ν i₂
  unfold aux_sym_9534
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact aux_lt_lem_432 (aux_lt_lem_432 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact aux_lt_lem_432 (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def finsuppDef_32 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma aux_eq_lem_3968 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    finsuppDef_32 i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [finsuppDef_32, Finsupp.equivMapDomain_apply]

private lemma aux_eq_lem_1959 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (finsuppDef_32 i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, aux_eq_lem_3968]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma aux_eq_lem_11006 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    finsuppDef_32 i₁ i₂ (finsuppDef_32 i₁ i₂ μ) = μ := by
  ext j
  simp [aux_eq_lem_3968]

private def finsetIUnionDef (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma aux_iff_lem_1781 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ finsetIUnionDef r k ↔ μ.degree ≤ k := by
  simp only [finsetIUnionDef, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_le_lem_202 (r k : ℕ) : (finsetIUnionDef r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : finsetIUnionDef r 0 ⊆ {0} := by
      intro μ hμ
      rw [aux_iff_lem_1781, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : finsetIUnionDef r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ finsetIUnionDef r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [aux_iff_lem_1781] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, aux_iff_lem_1781.2 hk⟩, by simp⟩
      · have aux_sym_8036 : ∃ i, μ i ≠ 0 := by
          by_contra aux_sym_3246
          simp only [not_exists, not_not] at aux_sym_3246
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => aux_sym_3246 i] at hk
          omega
        obtain ⟨i, hi⟩ := aux_sym_8036
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have aux_sym_1264 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have aux_sym_8921 : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← aux_sym_1264]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ finsetIUnionDef r k := aux_iff_lem_1781.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using aux_sym_1264
    calc (finsetIUnionDef r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (finsetIUnionDef r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma finsupp_eq_lem_45 {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem aux_sym_5648 : sumDef_146 := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := aux_decl_961 r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have h_step_10939 : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => aux_sym_9534 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have h_step_2030 : aux_sym_9534 m i₁ i₂ μ = aux_sym_9534 m i₁ i₂ ν := by
        rcases lt_trichotomy (aux_sym_9534 m i₁ i₂ μ) (aux_sym_9534 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (aux_lt_lem_432 hlt (h_step_10939 μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (aux_lt_lem_432 hgt (h_step_10939 ν hν)))
      have hc : code μ = code ν := by
        simp only [h_step_2030] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact aux_lt_lem_432 (aux_lt_lem_878 hμ hν h) (h_step_10939 ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (finsuppDef_32 i₁ i₂) (finsuppDef_32 i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [aux_iff_lem_541, aux_eq_lem_1959]
      exact aux_iff_lem_541.1 hμ
    · intro μ hμ
      rw [aux_iff_lem_541, aux_eq_lem_1959]
      exact aux_iff_lem_541.1 hμ
    · intro μ _
      exact aux_eq_lem_11006 i₁ i₂ μ
    · intro μ _
      exact aux_eq_lem_11006 i₁ i₂ μ
    · intro μ _
      rw [aux_eq_lem_1959, aux_eq_lem_3968, Equiv.swap_apply_right]
  · calc (aux_decl_961 r m).card ≤ (finsetIUnionDef r m).card := by
          refine card_le_card fun μ hμ => aux_iff_lem_1781.2 ?_
          exact (aux_iff_lem_541.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_le_lem_202 r m
  · have hsub : (aux_decl_961 r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨h_step_23756, aux_sym_8921⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (finsupp_eq_lem_45 aux_sym_8921).symm⟩
      rw [mem_Ico, ← aux_sym_8921]
      exact aux_iff_lem_541.1 h_step_23756
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem aux_lem_24483 : sumDef_146 := aux_sym_5648

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058

theorem aux_lem_10570 : AuxStruct141 where
  code := aux_lem_15877
  aux_sym_6956 := aux_lem_31571 aux_lem_28854 aux_lem_4885 aux_lem_2590
      aux_lem_21579 (aux_lem_6198 aux_lem_15886)
  denominator := aux_lem_1777
  finite := aux_lem_24548
  infinite := aux_lem_22459
  kernel := aux_lem_25048
  aux_sym_2690 := aux_lem_12155
  aux_sym_3599 := aux_lem_14593
  extend := aux_lem_2075
  value := aux_lem_4634
  generators := aux_lem_23653
  aux_sym_654 := aux_lem_21380 aux_lem_29394 aux_lem_8919
      aux_lem_26412
  conductor := aux_lem_20699
  maximal := aux_lem_30959
  fld_88 := aux_lem_2866
  power := aux_lem_17067
  symbol := aux_lem_5211
  fld_492 := aux_lem_1561
  aux_sym_3864 := aux_lem_23093
  aux_sym_3251 := aux_lem_27172
  normal := aux_lem_12592
  inverse := aux_lem_6314
  parameter := aux_lem_20561
  small := aux_lem_32927
  monomial := aux_lem_4856
  shift := aux_lem_7573
  order := aux_lem_24483
  flag := aux_lem_17817
  aux_sym_8128 := aux_lem_8634
  presentation := aux_lem_17443
  data := aux_lem_12614

theorem aux_lem_21790 : numberFieldDef_203 := aux_lem_25999 aux_lem_10570

end aux_sym_5167.aux_sym_10058
