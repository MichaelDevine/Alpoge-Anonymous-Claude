module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Polynomial

open Classical in
private theorem abelian_heights_eq_lem_1762 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (abelianHeightsDef_358 j₀ t).map f = abelianHeightsDef_358 j₀ (f t) := by
  unfold abelianHeightsDef_358
  split_ifs <;> ext <;> simp [map_ofNat]

open Classical in
private theorem abelian_heights_eq_lem_2752 {R S : Type} [Field R] [Field S] [Algebra R S]
    (j₀ : ℤ) : (abelianHeightsDef_358 j₀ (0 : R)).baseChange S = abelianHeightsDef_358 j₀ (0 : S) := by
  rw [baseChange, abelian_heights_eq_lem_1762, map_zero]

open Classical in
private theorem abelian_heights_ne_zero_lem_174 {K : Type} [Field K] [CharZero K] {j₀ : ℤ}
    (hj : j₀ = 0 ∨ j₀ = 1728) : (abelianHeightsDef_358 j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    simp [abelianHeightsDef_358, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem abelian_heights_eq_lem_1384 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 h with hy | hy
  · left
    subst h hy
    rfl
  · right
    subst h hy
    rfl

open Classical in
private theorem prime_separable_eq_zero_of_zmod_lem {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

open Classical in
private theorem separable_prop_of_prime_lem_2 (hB : PrimeProdZmodStruct) (hR : AbelianHeightsStruct80) {j₀ : ℤ}
    {p : ℕ} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((abelianHeightsDef_358 j₀ (0 : ℚ)).preΨ p).Separable := by
  have := Fact.mk hp
  set W := abelianHeightsDef_358 j₀ (0 : ℚ) with hW
  obtain ⟨e, ⟨hinj, -⟩, -⟩ := hB ℚ W p (abelian_heights_ne_zero_lem_174 hj) (by omega)
  set AlgClosureLoc6 := AlgebraicClosure ℚ
  have : CharZero AlgClosureLoc6 := (RingHom.charZero_iff (algebraMap ℚ AlgClosureLoc6).injective).1 inferInstance
  set f := (W.baseChange AlgClosureLoc6).preΨ p with hf
  have h_step_hyp_23872 : f = (W.preΨ p).map (algebraMap ℚ AlgClosureLoc6) := map_preΨ _ _ _
  have hp0 : ((p : ℤ) : AlgClosureLoc6) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := preΨ_ne_zero _ hp0
  have IsPolyCoeffNatDegLePred6 : f.natDegree = (p ^ 2 - 1) / 2 := by
    rw [hf, natDegree_preΨ _ hp0]
    have : ¬ Even (p : ℤ) := by
      rw [Int.not_even_iff_odd]
      exact_mod_cast hodd
    simp [this]
  have hΔ : (W.baseChange AlgClosureLoc6).Δ ≠ 0 := by
    rw [hW, abelian_heights_eq_lem_2752]
    exact abelian_heights_ne_zero_lem_174 hj
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (e v).xRep 0 ∈ f.roots.toFinset := by
    intro v core_arithmetic_eq_lem_15176
    have coeff_ne_zero_of_val_lem : e v ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (hinj (h.trans (map_zero e).symm))
    have h_step_hyp_14332 : p • e v = 0 := by rw [← map_nsmul, prime_separable_eq_zero_of_zmod_lem, map_zero]
    have := (hR AlgClosureLoc6 (W.baseChange AlgClosureLoc6) (e v) p hΔ hodd (by exact_mod_cast hp0) coeff_ne_zero_of_val_lem).1 h_step_hyp_14332
    rw [Multiset.mem_toFinset, mem_roots core_arithmetic_eq_zero_lem_46]
    exact this
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  have hs : s.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have h_step_hyp_26934 : ∀ b ∈ s.image (fun v => (e v).xRep 0),
      (s.filter (fun a => (e a).xRep 0 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_image.1 hb
    have abs_sum_le_lem_246 : v ≠ 0 := (Finset.mem_erase.1 core_arithmetic_eq_lem_15176).1
    have hsub : s.filter (fun a => (e a).xRep 0 = (e v).xRep 0) ⊆ {v, -v} := by
      intro u hu
      obtain ⟨hus, h_step_hyp_61118⟩ := Finset.mem_filter.1 hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hus).1
      have coeff_ne_zero_of_val_lem : ∀ z : Fin 2 → ZMod p, z ≠ 0 → e z ≠ 0 :=
        fun z hz h => hz (hinj (h.trans (map_zero e).symm))
      rcases abelian_heights_eq_lem_1384 (coeff_ne_zero_of_val_lem u hu0) (coeff_ne_zero_of_val_lem v abs_sum_le_lem_246) h_step_hyp_61118 with h | h
      · simp [hinj h]
      · rw [← map_neg] at h
        simp [hinj h]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have h_card_hyp_132 := Finset.card_le_mul_card_image s 2 h_step_hyp_26934
  have h_step_hyp_6472 : (s.image (fun v => (e v).xRep 0)).card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_image.1 hb
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 v (Finset.mem_erase.1 core_arithmetic_eq_lem_15176).1
  have h1 := Multiset.toFinset_card_le f.roots
  have h2 := card_roots' f
  have heq : f.roots.toFinset.card = f.roots.card := by omega
  have h_step_hyp_39696 := Multiset.toFinset_card_eq_card_iff_nodup.1 heq
  have hsep := (nodup_roots_iff_of_splits core_arithmetic_eq_zero_lem_46 (IsAlgClosed.splits f)).1 h_step_hyp_39696
  rw [h_step_hyp_23872] at hsep
  exact (separable_map (algebraMap ℚ AlgClosureLoc6)).1 hsep

open Classical in
private theorem abelian_heights_eq_lem_2084 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (n : ℤ) :
    (abelianHeightsDef_358 j₀ (0 : K)).preΨ n =
      ((abelianHeightsDef_358 j₀ (0 : ℚ)).preΨ n).map (algebraMap ℚ K) := by
  rw [← map_preΨ, ← baseChange, abelian_heights_eq_lem_2752]

open Classical in
private theorem poly_deriv_ne_zero_of_mvpoly_lem (hB : PrimeProdZmodStruct) (hR : AbelianHeightsStruct80)
    {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {p : ℕ}
    {P : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) :
    ((abelianHeightsDef_358 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 := by
  have coeff_ne_zero_of_val_lem : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have h_step_hyp_14332 : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hx := (hR K _ P p (abelian_heights_ne_zero_lem_174 hj) hodd (by exact_mod_cast hp.ne_zero)
    coeff_ne_zero_of_val_lem).1 h_step_hyp_14332
  have hsep : ((abelianHeightsDef_358 j₀ (0 : K)).preΨ p).Separable := by
    rw [abelian_heights_eq_lem_2084]
    exact (separable_prop_of_prime_lem_2 hB hR hj hp h5).map
  exact hsep.eval₂_derivative_ne_zero (RingHom.id K) hx

open Classical in
private noncomputable def absDef_282 {E : Type} [Field E] {W : WeierstrassCurve E} :
    W.toAffine.Point → Finset E
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem witt_subspace_exists_of_supp_lem {K : Type} [Field K] (W : WeierstrassCurve K)
    (M : IntermediateField K (AlgebraicClosure K))
    (T : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hT : ∀ z ∈ absDef_282 T, z ∈ M) :
    ∃ Q : (W.baseChange M).toAffine.Point, Affine.Point.map (W' := W) M.val Q = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hx : x ∈ M := hT x (by simp [absDef_282])
    have hy : y ∈ M := hT y (by simp [absDef_282])
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩
      ((Affine.baseChange_nonsingular (W := W) (f := M.val) M.val.injective ⟨x, hx⟩
        ⟨y, hy⟩).1 h),
      rfl⟩

open Classical in
private theorem polynomial_rings_eq_lem_5690 {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

open Classical in
private theorem deriv_val_eq_lem_2 (hB : PrimeProdZmodStruct) (hS : PrimeSpectrumPrimeCardStruct4)
    {K : Type} [Field K] [NumberField K] {j₀ : ℤ} {p : ℕ}
    {P : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K (6 * p : K) = 1) :
    w.valuation K (((abelianHeightsDef_358 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  have coeff_ne_zero_of_val_lem : P ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (addOrderOf_zero (G := (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point) ▸ hP)
  have h_step_hyp_14332 : p • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  have := Fact.mk hp
  obtain ⟨e, ⟨hinj, -⟩, -⟩ :=
    hB K (abelianHeightsDef_358 j₀ (0 : K)) p (abelian_heights_ne_zero_lem_174 hj) (by omega)
  set AlgClosureLoc6 := AlgebraicClosure K
  set S : Finset AlgClosureLoc6 := Finset.univ.biUnion fun v => absDef_282 (e v)
  set M := IntermediateField.adjoin K (S : Set AlgClosureLoc6)
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := NumberField.of_module_finite K M
  have hlift : ∀ v, ∃ Q : ((abelianHeightsDef_358 j₀ (0 : K)).baseChange M).toAffine.Point,
      Affine.Point.map (W' := abelianHeightsDef_358 j₀ (0 : K)) M.val Q = e v := fun v =>
    witt_subspace_exists_of_supp_lem _ M (e v) fun z hz =>
      IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hz⟩)
  choose lift hlift using hlift
  have h_inj_hyp_176 := Affine.Point.map_injective (W' := abelianHeightsDef_358 j₀ (0 : K)) M.val
  have h_inj_hyp_354 : Function.Injective lift := fun a b h => hinj (by rw [← hlift a, ← hlift b, h])
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).image lift
  have hs : s.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ h_inj_hyp_354, Finset.card_univ]
    simp
  have h_mem_hyp_3290 : ∀ Q ∈ s, p • Q = 0 := by
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    apply h_inj_hyp_176
    rw [map_nsmul, hlift, ← map_nsmul, prime_separable_eq_zero_of_zmod_lem, map_zero, map_zero]
  obtain ⟨Q, h_step_hyp_44898, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) w.asIdeal
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, h_step_hyp_44898.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hQ
  have zmodDef_48 : ∀ x : K, w.valuation K x ^ w.asIdeal.ramificationIdx' w'.asIdeal =
      w'.valuation M (algebraMap K M x) := HeightOneSpectrum.valuation_liesOver M w w'
  have he : w.asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot
  have hw' : w'.valuation M (6 * p : M) = 1 := by
    have core_arithmetic_eq_lem_23628 := zmodDef_48 (6 * p)
    rw [hw, one_pow] at core_arithmetic_eq_lem_23628
    simpa [map_ofNat] using core_arithmetic_eq_lem_23628.symm
  set P' := Affine.Point.map (W' := abelianHeightsDef_358 j₀ (0 : K)) (Algebra.ofId K M)
    (show ((abelianHeightsDef_358 j₀ (0 : K)).baseChange K).toAffine.Point from P)
  have h_eq_hyp_6688 :=
    Affine.Point.map_injective (W' := abelianHeightsDef_358 j₀ (0 : K)) (F := K) (Algebra.ofId K M)
  have h_poly_hyp_96 : P' ≠ 0 := fun h => coeff_ne_zero_of_val_lem (h_eq_hyp_6688 (h.trans (map_zero _).symm))
  have h_step_hyp_10582 : p • P' = 0 := by
    rw [← map_nsmul]
    exact (congrArg _ h_step_hyp_14332).trans (map_zero _)
  have hψ : ((abelianHeightsDef_358 j₀ (0 : K)).baseChange M).preΨ p =
      ((abelianHeightsDef_358 j₀ (0 : K)).preΨ p).map (algebraMap K M) := map_preΨ _ _ _
  have hsep := hS M w' j₀ p
  rw [← abelian_heights_eq_lem_2752 (R := K)] at hsep
  obtain ⟨-, h2, -⟩ := hsep (s := s) hj hp h5 hw' hs (by convert h_mem_hyp_3290) P' P'
    (by convert h_step_hyp_10582) (by convert h_step_hyp_10582) h_poly_hyp_96
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl coeff_ne_zero_of_val_lem
  have hx : P'.xRep 0 = algebraMap K M x := rfl
  rw [hx, hψ, derivative_map, eval_map, eval₂_at_apply, ← zmodDef_48] at h2
  exact polynomial_rings_eq_lem_5690 he h2

open Classical in
private theorem abelian_heights_prop_lem_262 (hB : PrimeProdZmodStruct) (hR : AbelianHeightsStruct80)
    (hS : PrimeSpectrumPrimeCardStruct4) : PrimeSpectrumDerivPrimeStruct := by
  intro K _ _ j₀ p P hj hp h5 hP
  exact ⟨poly_deriv_ne_zero_of_mvpoly_lem hB hR hj hp h5 hP,
    fun _ w hw _ => deriv_val_eq_lem_2 hB hS hj hp h5 hP w hw⟩

open Classical in
theorem abelian_heights_eq_lem_54 : IsAbelianHeightsEqPred264 :=
  fun hB hR hS => abelian_heights_prop_lem_262 hB hR hS

end Corollaries
