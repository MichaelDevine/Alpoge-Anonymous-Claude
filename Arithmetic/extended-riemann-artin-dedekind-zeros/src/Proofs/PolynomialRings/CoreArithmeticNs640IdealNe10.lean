import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.WittSubspace.CoreArithmeticNs640IdealEq70
import Proofs.WittSubspace.CoreArithmeticNs640IdealEqZero
import Proofs.WittSubspace.CoreArithmeticNs640IdealEq174
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceMemPart3
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceMemPart2
import Proofs.MatrixLinear.CoreArithmeticNs640SumMemSubmodule
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceDvd
import Proofs.WittSubspace.CoreArithmeticNs640WittSubspaceEq

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma ideal_ne_lem_10 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'

private lemma polynomial_rings_eq_of_ideal_lem_32 (p q : Ideal (𝓞 K)) (hp : p.IsMaximal) (m : ℕ) :
    ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (p ^ m) q = if q = p then m else 0 := by
  unfold ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10
  have hirr : Irreducible p := (Ideal.prime_of_isPrime (ideal_ne_lem_10 p hp) hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq, Multiset.count_nsmul,
    Multiset.count_singleton]
  split_ifs <;> simp

theorem card_le_of_ideal_lem {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ F : Finset Kˣ, n ^ (S.card + nrComplexPlaces K) ≤ F.card ∧
      (∀ u ∈ F, u ∈ ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S) ∧
      ∀ u ∈ F, ∀ v ∈ F, u * v⁻¹ ∈ idealDef_82 K n → u = v := by
  classical
  obtain ⟨V, hV⟩ := ideal_eq_lem_70 S hS
  obtain ⟨m, hm0, hm⟩ := (ideal_eq_lem_174 (K := K))
  set U := ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S with hU
  have hmul : ∀ x y : Kˣ, Multiplicative.toAdd (V (x * y)) =
      Multiplicative.toAdd (V x) + Multiplicative.toAdd (V y) := by
    intro x y; rw [map_mul, toAdd_mul]
  have hinv : ∀ x : Kˣ, Multiplicative.toAdd (V x⁻¹) = - Multiplicative.toAdd (V x) := by
    intro x; rw [map_inv, toAdd_inv]
  have h_step_hyp_11266 : ∀ (x : Kˣ) (k : ℤ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_zpow, toAdd_zpow]
  have h_le_hyp_7666 : ∀ (x : Kˣ) (k : ℕ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_pow, toAdd_pow]
  let Λ : Submodule ℤ (S → ℤ) :=
    { carrier := {w | ∃ u ∈ U, Multiplicative.toAdd (V u) = w}
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
        exact ⟨u * v, U.mul_mem hu core_arithmetic_eq_lem_15176, hmul u v⟩
      zero_mem' := ⟨1, U.one_mem, by rw [map_one, toAdd_one]⟩
      smul_mem' := by
        rintro c _ ⟨u, hu, rfl⟩
        exact ⟨u ^ c, U.zpow_mem hu c, h_step_hyp_11266 u c⟩ }
  have h_iff_hyp_32 : ∀ u ∈ U, Multiplicative.toAdd (V u) ∈ Λ := fun u hu => ⟨u, hu, rfl⟩
  let ι₀ : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have h_inj_hyp_350 : ∀ u : (𝓞 K)ˣ, ((ι₀ u : Kˣ) : K) = ((u : 𝓞 K) : K) := fun u => rfl
  have h_step_hyp_13842 : ∀ u : (𝓞 K)ˣ, ι₀ u ∈ U := by
    intro u
    refine witt_subspace_mem_of_ideal_lem_6 S (u : 𝓞 K) (ι₀ u) (h_inj_hyp_350 u) ?_
    intro q hq hle
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, top_le_iff] at hle
    exact absurd hle hq.ne_top
  have h_step_hyp_18212 : ∀ u : (𝓞 K)ˣ, Multiplicative.toAdd (V (ι₀ u)) = 0 := by
    intro u; funext p
    rw [hV (u : 𝓞 K) (ι₀ u) (h_inj_hyp_350 u) p, Pi.zero_apply]
    unfold ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero, Nat.cast_zero]
  have h_prod_hyp_2 : ∀ p : S, ∃ π ∈ U,
      Multiplicative.toAdd (V π) = (m : ℤ) • Pi.single p (1 : ℤ) := by
    intro p
    have h_step_hyp_17222 := hS p.1 p.2
    obtain ⟨x, hx⟩ := hm p.1 (ideal_ne_lem_10 p.1 h_step_hyp_17222)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.mpr rfl] at hx
      exact (pow_ne_zero m (ideal_ne_lem_10 p.1 h_step_hyp_17222)) hx.symm
    have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
    refine ⟨Units.mk0 (x : K) hxK, ?_, ?_⟩
    · refine witt_subspace_mem_of_ideal_lem_6 S x _ rfl ?_
      intro q hq hle
      rw [hx] at hle
      have hpq : p.1 ≤ q := by
        have := hq.isPrime
        exact Ideal.IsPrime.le_of_pow_le hle
      rw [← h_step_hyp_17222.eq_of_le hq.ne_top hpq]
      exact p.2
    · funext q
      rw [hV x _ rfl q, hx, polynomial_rings_eq_of_ideal_lem_32 p.1 q.1 h_step_hyp_17222 m]
      by_cases h : q = p
      · subst h; simp
      · have h' : q.1 ≠ p.1 := fun h' => h (Subtype.ext h')
        simp [h, h']
  choose π h_step_hyp_27580 h_step_hyp_30716 using h_prod_hyp_2
  have hΛ : ∀ v : S → ℤ, (m : ℤ) • v ∈ Λ := by
    intro v
    have core_arithmetic_eq_lem_15176 : (m : ℤ) • v = ∑ p : S, v p • Multiplicative.toAdd (V (π p)) := by
      funext q
      simp [h_step_hyp_30716, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [core_arithmetic_eq_lem_15176]
    exact Λ.sum_mem fun p _ => Λ.smul_mem _ (h_iff_hyp_32 _ (h_step_hyp_27580 p))
  obtain ⟨b, h_step_hyp_60220, hb⟩ := sum_mem_of_submodule_lem Λ (m := (m : ℤ)) (by exact_mod_cast hm0) hΛ (n : ℤ)
  have h_exists_hyp_108 : ∀ i, ∃ u ∈ U, Multiplicative.toAdd (V u) = b i := fun i => h_step_hyp_60220 i
  choose s hsU finrank_le_lem_260 using h_exists_hyp_108
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  obtain ⟨F₀, h_step_hyp_22634, hF₀⟩ := card_exists_lem_94 core_arithmetic_le_lem_1142 (witt_subspace_dvd_lem_18 core_arithmetic_le_lem_1142 hζ)
  let f : (𝓞 K)ˣ × (S → Fin n) → Kˣ := fun a => ι₀ a.1 * ∏ i, s i ^ (a.2 i : ℕ)
  have hfU : ∀ a, f a ∈ U := fun a =>
    U.mul_mem (h_step_hyp_13842 a.1) (U.prod_mem fun i _ => U.pow_mem (hsU i) _)
  have h_cont_hyp_40 : ∀ a, Multiplicative.toAdd (V (f a)) = ∑ i, ((a.2 i : ℕ) : ℤ) • b i := by
    intro a
    simp only [f, hmul, h_step_hyp_18212, zero_add, map_prod, toAdd_prod, h_le_hyp_7666, finrank_le_lem_260, natCast_zsmul]
  have key : ∀ a ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)),
      ∀ a' ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)), f a * (f a')⁻¹ ∈ idealDef_82 K n → a = a' := by
    rintro ⟨u, c⟩ ha ⟨u', c'⟩ ha' deriv_coeff_nat_deg_le_lem_6
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at ha ha'
    obtain ⟨β, hβ⟩ := deriv_coeff_nat_deg_le_lem_6
    simp only [powMonoidHom_apply] at hβ
    have h_step_hyp_34230 : β ∈ U :=
      witt_subspace_mem_of_ideal_lem_12 S core_arithmetic_le_lem_1142 β (hβ ▸ U.mul_mem (hfU _) (U.inv_mem (hfU _)))
    have hsum : ∑ i, (((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ)) • b i =
        (n : ℤ) • Multiplicative.toAdd (V β) := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ
      simp only [hmul, hinv, h_le_hyp_7666, h_cont_hyp_40] at h1
      rw [natCast_zsmul, h1]
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_add_neg, add_smul, neg_smul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hc : c = c' := by
      funext i
      have hd := hb _ _ (h_iff_hyp_32 β h_step_hyp_34230) hsum i
      have h1 := (c i).isLt
      have h2 := (c' i).isLt
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      apply Fin.ext
      omega
    subst hc
    have hβ' : β ^ n = ι₀ (u * u'⁻¹) := by
      rw [hβ, map_mul, map_inv]
      simp only [f]
      group
    have h_step_hyp_59466 : V β = 1 := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ'
      simp only [h_le_hyp_7666, h_step_hyp_18212] at h1
      have h2 : Multiplicative.toAdd (V β) = 0 := by
        rcases smul_eq_zero.mp h1 with h | h
        · omega
        · exact h
      exact toAdd_eq_zero.mp h2
    obtain ⟨γ, hγ⟩ := witt_subspace_eq_of_ideal_lem_30 S hS V hV β h_step_hyp_34230 h_step_hyp_59466
    have h_step_hyp_3288 : ι₀ γ = β := Units.ext (by rw [h_inj_hyp_350]; exact hγ)
    have h_step_hyp_24928 : u * u'⁻¹ = γ ^ n := by
      apply Units.map_injective (f := (algebraMap (𝓞 K) K).toMonoidHom)
        (IsFractionRing.injective (𝓞 K) K)
      change ι₀ (u * u'⁻¹) = ι₀ (γ ^ n)
      rw [map_pow, h_step_hyp_3288, hβ']
    have huu' : u = u' := hF₀ u ha u' ha' ⟨γ, h_step_hyp_24928⟩
    rw [huu']
  refine ⟨(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))).image f, ?_, ?_, ?_⟩
  · have hinj : Set.InjOn f ↑(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))) := by
      intro a ha a' ha' h
      exact key a ha a' ha' ⟨1, by simp [h]⟩
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]
    have hrank : nrComplexPlaces K ≤ Units.rank K + 1 := by
      have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
      unfold Units.rank
      omega
    calc n ^ (S.card + nrComplexPlaces K) ≤ n ^ (S.card + (Units.rank K + 1)) :=
          Nat.pow_le_pow_right core_arithmetic_le_lem_1142 (by omega)
      _ = n ^ (Units.rank K + 1) * n ^ S.card := by rw [pow_add, mul_comm]
      _ ≤ F₀.card * n ^ S.card := Nat.mul_le_mul_right _ h_step_hyp_22634
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact hfU a
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
    rw [key a ha a' ha' hxy]

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
