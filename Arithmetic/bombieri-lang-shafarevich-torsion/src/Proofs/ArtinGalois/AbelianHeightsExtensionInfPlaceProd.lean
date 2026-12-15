module
public import Proofs.AbelianHeights.AbelianHeights86

public section

namespace Arithmetic2.AbelianHeights

open NumberField Height Module

section Extension

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]

private lemma inf_place_prop_of_prod_lem_24 (F : Type) [Field F] [NumberField F]
    (f : InfinitePlace F → ℝ) :
    ∏ v : InfinitePlace F, f v ^ v.mult = ∏ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f v)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert (InfinitePlace.card_filter_mk_eq v).symm

private lemma finrank_card_eq_lem_36 (ψ : L →+* ℂ) :
    Nat.card {φ : K →+* ℂ // φ.comp (algebraMap L K) = ψ} = finrank L K := by
  let := ψ.toAlgebra
  rw [← AlgHom.card L K ℂ, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun φ => AlgHom.mk φ.1 (fun r => by
        simpa [RingHom.algebraMap_toAlgebra] using RingHom.congr_fun φ.2 r)
      invFun := fun f => ⟨f.toRingHom, by
        ext r; simp [RingHom.algebraMap_toAlgebra]⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

private lemma finrank_prop_of_prod_lem (g : (L →+* ℂ) → ℝ) :
    ∏ φ : K →+* ℂ, g (φ.comp (algebraMap L K)) = ∏ ψ : L →+* ℂ, g ψ ^ finrank L K := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : K →+* ℂ => φ.comp (algebraMap L K))
    (fun φ => g (φ.comp (algebraMap L K)))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g ψ)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← finrank_card_eq_lem_36 (K := K) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma inf_place_finrank_prod_eq_lem_12 {ι : Type} (x : ι → L) :
    ∏ v : InfinitePlace K, (⨆ i, v (algebraMap L K (x i))) ^ v.mult =
      (∏ v : InfinitePlace L, (⨆ i, v (x i)) ^ v.mult) ^ finrank L K := by
  rw [inf_place_prop_of_prod_lem_24 K (fun v => ⨆ i, v (algebraMap L K (x i))),
    inf_place_prop_of_prod_lem_24 L (fun v => ⨆ i, v (x i)), ← Finset.prod_pow]
  simp only [InfinitePlace.apply]
  exact finrank_prop_of_prod_lem (K := K) (fun ψ => ⨆ i, ‖ψ (x i)‖)

end Extension

section Integral

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]
  {ι : Type} [Finite ι]

omit [NumberField L] [NumberField K] in
private lemma artin_galois_eq_lem_3252 (a : 𝓞 L) :
    ((algebraMap (𝓞 L) (𝓞 K) a : 𝓞 K) : K) = algebraMap L K (a : L) := by
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

private lemma finrank_eq_lem_334 (a : ι → 𝓞 L) (ha : a ≠ 0) :
    mulHeight (fun i => algebraMap L K (a i)) = mulHeight (fun i => (a i : L)) ^ finrank L K := by
  set b : ι → 𝓞 K := fun i => algebraMap (𝓞 L) (𝓞 K) (a i) with h_step_hyp_54758
  have hcoe : ∀ i, ((b i : 𝓞 K) : K) = algebraMap L K (a i) := fun i =>
    artin_galois_eq_lem_3252 (a i)
  have hb : b ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine Function.ne_iff.mpr ⟨i, fun h => hi ?_⟩
    have h' : ((b i : 𝓞 K) : K) = 0 := by simp [h]
    rw [hcoe] at h'
    exact_mod_cast (map_eq_zero _).mp h'
  have h1 := absNorm_mul_finprod_finitePlace_eq_one ha
  have h2 := absNorm_mul_finprod_finitePlace_eq_one hb
  have h_mem_hyp_2074 : Ideal.span (Set.range b) =
      (Ideal.span (Set.range a)).map (algebraMap (𝓞 L) (𝓞 K)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h_mem_hyp_2074, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 K) K] at h2
  simp_rw [hcoe] at h2
  have hxL : (fun i => (a i : L)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hxK : (fun i => algebraMap L K (a i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    exact Function.ne_iff.mpr ⟨i, by rw [← hcoe]; simpa using hi⟩
  rw [NumberField.mulHeight_eq hxL, NumberField.mulHeight_eq hxK, mul_pow,
    inf_place_finrank_prod_eq_lem_12]
  congr 1
  set N : ℕ := (Ideal.span (Set.range a)).absNorm
  have hN : (N : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  refine mul_left_cancel₀ (pow_ne_zero (finrank L K) hN) ?_
  rw [← mul_pow, h1, one_pow]
  exact_mod_cast h2

end Integral

section General

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]
  {ι : Type} [Finite ι]

private lemma log_height_finrank_eq_lem_34 (x : ι → L) :
    logHeight (fun i => algebraMap L K (x i)) = finrank L K * logHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨⟨c, hc⟩, hcx⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) x
  have h_eq_hyp_8606 : ∀ i, ∃ r : 𝓞 L, algebraMap (𝓞 L) L r = c • x i := hcx
  choose a ha using h_eq_hyp_8606
  set c' : L := algebraMap (𝓞 L) L c with h_step_hyp_8686
  have hc' : c' ≠ 0 := by
    rw [h_step_hyp_8686, ← RingOfIntegers.coe_eq_algebraMap]
    exact_mod_cast nonZeroDivisors.ne_zero hc
  have hax : (fun i => (a i : L)) = c' • x := by
    funext i
    rw [RingOfIntegers.coe_eq_algebraMap, ha i, Algebra.smul_def]
    rfl
  have ha0 : a ≠ 0 := by
    intro h
    apply hx
    funext i
    have hi := congrFun hax i
    simp only [h, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
    simpa [hc'] using hi.symm
  have hK : (fun i => algebraMap L K (a i)) =
      algebraMap L K c' • fun i => algebraMap L K (x i) := by
    funext i
    have hi := congrFun hax i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hKc : algebraMap L K c' ≠ 0 := (map_ne_zero _).mpr hc'
  rw [← logHeight_smul_eq_logHeight _ hKc, ← hK, ← logHeight_smul_eq_logHeight x hc', ← hax,
    logHeight_eq_log_mulHeight, finrank_eq_lem_334 a ha0, Real.log_pow,
    logHeight_eq_log_mulHeight]

private lemma log_height_finrank_eq_lem_42 (x : ι → L) :
    logHeight (fun i => algebraMap L K (x i)) / finrank ℚ K = logHeight x / finrank ℚ L := by
  rw [log_height_finrank_eq_lem_34, ← Module.finrank_mul_finrank ℚ L K]
  have h1 : (finrank L K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  push_cast
  field_simp

end General

private lemma log_height_finrank_eq_lem_64 (L L' ι : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] [Finite ι] (w : ι → L') :
    abelianHeightsDef_280 L w = finrank ℚ L * (logHeight w / finrank ℚ L') := by
  unfold abelianHeightsDef_280
  rw [← Module.finrank_mul_finrank ℚ L L']
  have h1 : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  push_cast
  field_simp

theorem artin_galois_eq_lem_2454 : IsAbelianHeightsNeZeroPred16 := by
  intro L L₁ L₂ ι ι' _ _ _ _ _ _ _ _ _ _ i₁ i₂ e w₁ w₂ κ _ hκ hw
  rw [log_height_finrank_eq_lem_64, log_height_finrank_eq_lem_64]
  congr 1
  let E₁ : IntermediateField ℚ ℂ := i₁.toRatAlgHom.fieldRange
  let E₂ : IntermediateField ℚ ℂ := i₂.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := E₁ ⊔ E₂
  have : FiniteDimensional ℚ E₁ :=
    (AlgEquiv.ofInjectiveField i₁.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ E₂ :=
    (AlgEquiv.ofInjectiveField i₂.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup E₁ E₂
  have : NumberField E := {}
  let f₁ : L₁ →+* E := i₁.codRestrict E fun x =>
    le_sup_left (a := E₁) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  let f₂ : L₂ →+* E := i₂.codRestrict E fun x =>
    le_sup_right (a := E₁) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  have h₁ : logHeight w₁ / finrank ℚ L₁ = logHeight (fun j => f₁ (w₁ j)) / finrank ℚ E := by
    let := f₁.toAlgebra
    exact (log_height_finrank_eq_lem_42 w₁).symm
  have h₂ : logHeight w₂ / finrank ℚ L₂ = logHeight (fun j => f₂ (w₂ j)) / finrank ℚ E := by
    let := f₂.toAlgebra
    exact (log_height_finrank_eq_lem_42 w₂).symm
  rw [h₁, h₂]
  congr 1
  have hf₁ : ∀ x, ((f₁ x : E) : ℂ) = i₁ x := fun _ => rfl
  have hf₂ : ∀ x, ((f₂ x : E) : ℂ) = i₂ x := fun _ => rfl
  rcases eq_or_ne w₂ 0 with rfl | hw₂
  · have hw₁ : w₁ = 0 := by
      funext j
      have := hw j
      simp only [Pi.zero_apply, map_zero, mul_zero] at this
      simpa using this
    subst hw₁
    simp
  obtain ⟨j', hj'⟩ := Function.ne_iff.mp hw₂
  set j := e.symm j'
  have hj : w₂ (e j) ≠ 0 := by simpa [j] using hj'
  have hi₂ : i₂ (w₂ (e j)) ≠ 0 := (map_ne_zero _).mpr hj
  set κ' : E := f₁ (w₁ j) / f₂ (w₂ (e j))
  have hκ' : (κ' : ℂ) = κ := by
    simp only [κ', IntermediateField.coe_div, hf₁, hf₂, hw j]
    field_simp
  have h_ne_zero_hyp_472 : κ' ≠ 0 := by
    intro h
    apply hκ
    rw [← hκ', h, IntermediateField.coe_zero]
  have heq : (fun j => f₁ (w₁ j)) = κ' • ((fun j' => f₂ (w₂ j')) ∘ e) := by
    funext k
    apply Subtype.val_injective
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [IntermediateField.coe_mul, hκ', hf₁, hf₂, hw k]
  rw [heq, logHeight_smul_eq_logHeight _ h_ne_zero_hyp_472, logHeight_comp_equiv]

end Arithmetic2.AbelianHeights
