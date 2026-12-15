import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.WittSubspace.AllDegreesFormCoreArithmeticStruct184
import Proofs.WittSubspace.AllDegreesFormWittSubspaceLePart5
import Proofs.MatrixLinear.AllDegreesFormDualInfPlaceLe
import Proofs.MatrixLinear.AllDegreesFormMatrixLinearLePart3
import Proofs.WittSubspace.AllDegreesFormLemmasInfPlaceLogPart2
import Proofs.WittSubspace.AllDegreesFormCombinatoricsDisjoint
import Proofs.WittSubspace.AllDegreesFormWittSubspaceInfPart2
import Proofs.MatrixLinear.AllDegreesFormMatrixEq828Part2
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticLePart6
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsEqPart5
import Proofs.PolynomialRings.AllDegreesFormMvpolyPolySumPart2
import Proofs.MatrixLinear.AllDegreesFormCardSumMem
import Proofs.MatrixLinear.AllDegreesFormTaylorMvpolyPolyIdealPart3
import Proofs.MatrixLinear.AllDegreesFormExpansionMatrixLinearExpansionPart2
import Proofs.WittSubspace.AllDegreesFormFieldDiscrAbsLePart2
import Proofs.PolynomialRings.AllDegreesFormMainWittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceNs1022InfPlaceLePart2
import Proofs.PolynomialRings.AllDegreesFormTaylorPolynomialRingsExistsPart2
import Proofs.WittSubspace.AllDegreesFormCoeffEqMvpolyPart2
import Proofs.WittSubspace.AllDegreesFormNormPolynomialRingsEqPart2
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsEqPart6
import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart3
import Proofs.PolynomialRings.AllDegreesFormBoundsPolynomialRingsEqPart2
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsNs1352Part2
import Proofs.MatrixLinear.AllDegreesFormCoreArithmeticNs3010Part3
import Proofs.WittSubspace.AllDegreesFormProdMem200Part2
import Proofs.WittSubspace.AllDegreesFormBoundsInfPlaceLogPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField MvPolynomial

private theorem ideal_exists_of_prime_lem_12 {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (coeff_ne_zero_of_val_lem : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have h_mem_hyp_2074 : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have h_mem_hyp_1378 : t ∉ I := fun h ↦ ht (hIM h)
  have h_step_hyp_19980 : π ∉ I := by
    intro h
    refine coeff_ne_zero_of_val_lem (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left h_mem_hyp_1378
  have h_le_hyp_15442 : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (h_le_hyp_15442 i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := h_mem_hyp_2074 π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have h_step_hyp_36100 : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, h_step_hyp_36100, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have h_sum_le_hyp_118 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right h_step_hyp_19980
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! core_arithmetic_eq_lem_7230
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (core_arithmetic_eq_lem_7230 i)
    exact ht (by simpa using M.add_mem (hIM h_sum_le_hyp_118) hs)
  have h_ne_zero_hyp_298 : g j ∉ I := by
    intro h_exists_hyp_126
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ h_exists_hyp_126) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact h_step_hyp_19980 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with matrix_eq_zero_lem_168
  have h_step_hyp_2564 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [matrix_eq_zero_lem_168, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have polynomial_rings_eq_lem_2624 : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := h_mem_hyp_2074 P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_step_hyp_2564 i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have coreArithmeticDef_2274 : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [coreArithmeticDef_2274]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_step_hyp_2564 i)))
      exact (hI.mem_or_mem this).resolve_right h_ne_zero_hyp_298
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have h_step_hyp_59588 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, h_step_hyp_45678⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv polynomial_rings_eq_lem_2624
    have h_step_hyp_27416 : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * h_step_hyp_45678 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [h_step_hyp_27416]
    exact add_mem (Submodule.smul_mem_smul (h_le_hyp_15442 j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', h_le_hyp_13002, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N h_step_hyp_59588 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' h_le_hyp_13002
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0

private theorem matrix_linear_exists_of_ideal_prime_lem_4 {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, h_sum_hyp_280⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply h_sum_hyp_280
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

private theorem polynomial_rings_eq_lem_2568 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    value_2 s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [value_2, absProdMatrixDef, map_sum, map_prod]

theorem mvpoly_poly_eq_lem_210 : IsWittSubspaceEqPred116 := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with h_step_hyp_7710
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (polynomial_rings_eq_lem_2568 s c).symm.trans hc⟩
  have hrel : primePrimeDef s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have h_step_hyp_17222 : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at h_step_hyp_17222
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 h_step_hyp_17222)
  have coeff_ne_zero_of_val_lem : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have det_exists_lem_30 : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, h_dvd_hyp_212⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq h_dvd_hyp_212
  obtain ⟨π, hπ, a, ha, hloc⟩ := matrix_linear_exists_of_ideal_prime_lem_4 hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine ideal_exists_of_prime_lem_12 hM hle coeff_ne_zero_of_val_lem g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩

end Arithmetic2.AllDegreesForm

end

namespace Arithmetic2.AllDegreesForm

open Finset

private lemma deg_iff_lem_4 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ mvpolyPolyIdealDef_196 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [mvpolyPolyIdealDef_196, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma deg_le_lem_6 {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma core_arithmetic_lt_lem_266 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def IsDegLtPred4 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma core_arithmetic_lt_lem_594 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ mvpolyPolyIdealDef_196 r m)
    (hν : ν ∈ mvpolyPolyIdealDef_196 r m) (h : IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ) : IsDegLtPred4 m i₁ i₂ ν < IsDegLtPred4 m i₁ i₂ μ := by
  have hμm := (deg_iff_lem_4.1 hμ).2
  have h_step_hyp_20860 := (deg_iff_lem_4.1 hν).2
  have hμ₁ := deg_le_lem_6 μ i₁
  have hμ₂ := deg_le_lem_6 μ i₂
  have hν₁ := deg_le_lem_6 ν i₁
  have hν₂ := deg_le_lem_6 ν i₂
  unfold IsDegLtPred4
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact core_arithmetic_lt_lem_266 (core_arithmetic_lt_lem_266 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact core_arithmetic_lt_lem_266 (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def coreArithmeticDef_1646 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma core_arithmetic_eq_lem_6022 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    coreArithmeticDef_1646 i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [coreArithmeticDef_1646, Finsupp.equivMapDomain_apply]

private lemma deg_eq_lem_10 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (coreArithmeticDef_1646 i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, core_arithmetic_eq_lem_6022]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma core_arithmetic_eq_lem_17054 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    coreArithmeticDef_1646 i₁ i₂ (coreArithmeticDef_1646 i₁ i₂ μ) = μ := by
  ext j
  simp [core_arithmetic_eq_lem_6022]

private def IsDegIffPred2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma deg_iff_lem_14 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ IsDegIffPred2 r k ↔ μ.degree ≤ k := by
  simp only [IsDegIffPred2, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_abs_le_lem_56 (r k : ℕ) : (IsDegIffPred2 r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : IsDegIffPred2 r 0 ⊆ {0} := by
      intro μ hμ
      rw [deg_iff_lem_14, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : IsDegIffPred2 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ IsDegIffPred2 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [deg_iff_lem_14] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, deg_iff_lem_14.2 hk⟩, by simp⟩
      · have coeff_ne_zero_of_val_lem : ∃ i, μ i ≠ 0 := by
          by_contra core_arithmetic_eq_lem_7230
          simp only [not_exists, not_not] at core_arithmetic_eq_lem_7230
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => core_arithmetic_eq_lem_7230 i] at hk
          omega
        obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have matrix_linear_le_lem_250 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have IsPolyCoeffNatDegLePred6 : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← matrix_linear_le_lem_250]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ IsDegIffPred2 r k := deg_iff_lem_14.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using matrix_linear_le_lem_250
    calc (IsDegIffPred2 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (IsDegIffPred2 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma core_arithmetic_eq_of_deg_lem {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem core_arithmetic_eq_lem_12820 : IsCardDegSumExistsPred := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := mvpolyPolyIdealDef_196 r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have h_exp_eq_hyp_4 : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => IsDegLtPred4 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have h_eq_hyp_322 : IsDegLtPred4 m i₁ i₂ μ = IsDegLtPred4 m i₁ i₂ ν := by
        rcases lt_trichotomy (IsDegLtPred4 m i₁ i₂ μ) (IsDegLtPred4 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (core_arithmetic_lt_lem_266 hlt (h_exp_eq_hyp_4 μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (core_arithmetic_lt_lem_266 hgt (h_exp_eq_hyp_4 ν hν)))
      have hc : code μ = code ν := by
        simp only [h_eq_hyp_322] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact core_arithmetic_lt_lem_266 (core_arithmetic_lt_lem_594 hμ hν h) (h_exp_eq_hyp_4 ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (coreArithmeticDef_1646 i₁ i₂) (coreArithmeticDef_1646 i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [deg_iff_lem_4, deg_eq_lem_10]
      exact deg_iff_lem_4.1 hμ
    · intro μ hμ
      rw [deg_iff_lem_4, deg_eq_lem_10]
      exact deg_iff_lem_4.1 hμ
    · intro μ _
      exact core_arithmetic_eq_lem_17054 i₁ i₂ μ
    · intro μ _
      exact core_arithmetic_eq_lem_17054 i₁ i₂ μ
    · intro μ _
      rw [deg_eq_lem_10, core_arithmetic_eq_lem_6022, Equiv.swap_apply_right]
  · calc (mvpolyPolyIdealDef_196 r m).card ≤ (IsDegIffPred2 r m).card := by
          refine card_le_card fun μ hμ => deg_iff_lem_14.2 ?_
          exact (deg_iff_lem_4.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_abs_le_lem_56 r m
  · have hsub : (mvpolyPolyIdealDef_196 r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨h_exp_le_hyp_42, IsPolyCoeffNatDegLePred6⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (core_arithmetic_eq_of_deg_lem IsPolyCoeffNatDegLePred6).symm⟩
      rw [mem_Ico, ← IsPolyCoeffNatDegLePred6]
      exact deg_iff_lem_4.1 h_exp_le_hyp_42
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem core_arithmetic_eq_lem_18848 : IsCardDegSumExistsPred := core_arithmetic_eq_lem_12820

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_1242 : CoreArithmeticStruct184 where
  code := finrank_le_lem_158
  derivAbsDef_16 := witt_subspace_eq_lem_3396 witt_subspace_eq_lem_3082 matrix_linear_eq_lem_2046 witt_subspace_eq_lem_250
      core_arithmetic_eq_lem_16660 (matrix_linear_exists_lem_302 finrank_lt_lem_58)
  denominator := witt_subspace_eq_lem_156
  finite := combinatorics_graph_eq_lem_4624
  infinite := witt_subspace_eq_lem_2408
  kernel := core_arithmetic_eq_lem_19294
  mvpolyPolyDef_368 := core_arithmetic_eq_lem_9400
  core_arithmetic_eq_lem_8050 := polynomial_rings_eq_lem_3240
  extend := combinatorics_graph_le_lem_172
  value := matrix_linear_eq_lem_1946
  generators := polynomial_rings_eq_lem_5268
  sumDef_50 := polynomial_rings_eq_lem_4732 exp_eq_lem_126 polynomial_rings_eq_lem_1932
      polynomial_rings_eq_lem_5908
  conductor := abs_eq_lem_948
  maximal := matrix_linear_eq_lem_13046
  val_fld_206 := mvpoly_poly_eq_lem_210
  power := abs_mem_lem_218
  symbol := witt_subspace_eq_lem_530
  val_fld_1068 := mvpoly_poly_coeff_eq_zero_lem
  mvpoly_poly_ideal_eq_zero_lem_10 := polynomial_rings_eq_lem_5160
  val_fld_1864 := polynomial_rings_eq_lem_6082
  normal := witt_subspace_eq_lem_1316
  inverse := mvpoly_poly_eq_lem_498
  parameter := witt_subspace_eq_lem_2196
  small := polynomial_rings_eq_lem_7338
  monomial := polynomial_rings_eq_lem_1012
  shift := polynomial_rings_eq_lem_1616
  order := core_arithmetic_eq_lem_18848
  flag := polynomial_rings_eq_lem_3954
  matrix_linear_eq_lem_10358 := matrix_linear_eq_lem_3636
  presentation := witt_subspace_eq_lem_1856
  data := witt_subspace_eq_lem_1320

theorem core_arithmetic_eq_lem_16804 : CoreArithmeticStruct464 := core_arithmetic_eq_lem_20066 core_arithmetic_prop_lem_1242

end Arithmetic2.AllDegreesForm
