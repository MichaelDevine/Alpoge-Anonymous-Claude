module
public import Mathlib

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs260

open Height Module NumberField NumberField.InfinitePlace

theorem witt_subspace_prop_of_inf_place_prod_lem {K M : Type*} [Field K] [NumberField K] [CommMonoid M]
    (f : InfinitePlace K → M) :
    ∏ w : InfinitePlace K, f w ^ w.mult = ∏ φ : K →+* ℂ, f (mk φ) := by
  classical
  rw [← Finset.prod_fiberwise' Finset.univ mk f]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_const, card_filter_mk_eq]

theorem finrank_card_eq_lem_10 {L L' : Type*} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (ψ : L →+* ℂ)
    [DecidablePred fun φ : L' →+* ℂ ↦ φ.comp (algebraMap L L') = ψ] :
    Finset.card {φ : L' →+* ℂ | φ.comp (algebraMap L L') = ψ} = finrank L L' := by
  let _ : Algebra L ℂ := ψ.toAlgebra
  rw [← AlgHom.card L L' ℂ, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun φ ↦ { φ.1 with commutes' := fun r ↦ DFunLike.congr_fun φ.2 r }
      invFun := fun σ ↦ ⟨σ.toRingHom, σ.comp_algebraMap⟩
      left_inv := fun φ ↦ rfl
      right_inv := fun σ ↦ rfl }

theorem inf_place_finrank_prod_eq_lem_4 {L L' M : Type*} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] [CommMonoid M] (f : InfinitePlace L → M) :
    ∏ w : InfinitePlace L', f (w.comap (algebraMap L L')) ^ w.mult =
      (∏ v : InfinitePlace L, f v ^ v.mult) ^ finrank L L' := by
  classical
  rw [witt_subspace_prop_of_inf_place_prod_lem (fun w : InfinitePlace L' ↦ f (w.comap (algebraMap L L'))),
    witt_subspace_prop_of_inf_place_prod_lem, ← Finset.prod_pow]
  simp only [comap_mk]
  rw [← Finset.prod_fiberwise' Finset.univ (fun φ : L' →+* ℂ ↦ φ.comp (algebraMap L L'))
    (fun ψ ↦ f (mk ψ))]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  rw [Finset.prod_const, finrank_card_eq_lem_10]

theorem finrank_eq_lem_174 {ι L L' : Type*} [Finite ι] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] (x : ι → 𝓞 L) :
    mulHeight (fun i ↦ algebraMap L L' (x i)) = mulHeight (fun i ↦ (x i : L)) ^ finrank L L' := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have h_ne_zero_hyp_2044 : (x i₀ : L) ≠ 0 := by exact_mod_cast hi₀
  have hxL : (fun i ↦ (x i : L)) ≠ 0 := Function.ne_iff.mpr ⟨i₀, h_ne_zero_hyp_2044⟩
  have hyL : (fun i ↦ algebraMap L L' (x i)) ≠ 0 :=
    Function.ne_iff.mpr ⟨i₀, by simpa using h_ne_zero_hyp_2044⟩
  set y : ι → 𝓞 L' := fun i ↦ algebraMap (𝓞 L) (𝓞 L') (x i)
  have hcoe (i : ι) : ((y i : 𝓞 L') : L') = algebraMap L L' (x i) := rfl
  have hy : y ≠ 0 := by
    refine Function.ne_iff.mpr ⟨i₀, fun h ↦ h_ne_zero_hyp_2044 ?_⟩
    have h' := congrArg (fun a : 𝓞 L' ↦ (a : L')) h
    simpa [hcoe] using h'
  have hI : Ideal.span (Set.range y) =
      (Ideal.span (Set.range x)).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hN : (Ideal.span (Set.range y)).absNorm =
      (Ideal.span (Set.range x)).absNorm ^ finrank L L' := by
    rw [hI, Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 L) L (𝓞 L') L']
  have h1 := absNorm_mul_finprod_finitePlace_eq_one hx
  have h2 := absNorm_mul_finprod_finitePlace_eq_one hy
  simp only [hcoe, hN, Nat.cast_pow] at h2
  have h_mem_hyp_368 : ∏ w : InfinitePlace L', (⨆ i, w (algebraMap L L' (x i))) ^ w.mult =
      (∏ v : InfinitePlace L, (⨆ i, v (x i)) ^ v.mult) ^ finrank L L' :=
    inf_place_finrank_prod_eq_lem_4 (fun v : InfinitePlace L ↦ ⨆ i, v (x i))
  have hfin : ∏ᶠ w : FinitePlace L', ⨆ i, w (algebraMap L L' (x i)) =
      (∏ᶠ v : FinitePlace L, ⨆ i, v (x i)) ^ finrank L L' := by
    rw [eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_right h2, inv_pow]
  rw [NumberField.mulHeight_eq hxL, NumberField.mulHeight_eq hyL, h_mem_hyp_368, hfin, mul_pow]

theorem log_height_finrank_eq_lem_34 {ι L L' : Type*} [Finite ι] [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : ι → L) : logHeight (algebraMap L L' ∘ x) = finrank L L' * logHeight x := by
  have := Fintype.ofFinite ι
  set n : ℕ := ∏ i, Algebra.natDenominator (x i)
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ IsAlgebraic.natDenominator_ne_zero
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ (x i)))
  have hint (i : ι) : IsIntegral ℤ (n • x i) :=
    Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let a : ι → 𝓞 L := fun i ↦ ⟨n • x i, hint i⟩
  have prop_fld_1452 : (n : L) ≠ 0 := by exact_mod_cast hn
  have h_ne_zero_hyp_2046 : (n : L') ≠ 0 := by exact_mod_cast hn
  have e1 : logHeight x = logHeight (fun i ↦ (a i : L)) := by
    rw [← logHeight_smul_eq_logHeight x prop_fld_1452]
    congr 1
    ext i
    simp [a, nsmul_eq_mul]
  have e2 : logHeight (algebraMap L L' ∘ x) = logHeight (fun i ↦ algebraMap L L' (a i)) := by
    rw [← logHeight_smul_eq_logHeight _ h_ne_zero_hyp_2046]
    congr 1
    ext i
    simp [a, nsmul_eq_mul]
  rw [e1, e2, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    finrank_eq_lem_174, Real.log_pow]

end Arithmetic2.PolynomialRingsNs260
