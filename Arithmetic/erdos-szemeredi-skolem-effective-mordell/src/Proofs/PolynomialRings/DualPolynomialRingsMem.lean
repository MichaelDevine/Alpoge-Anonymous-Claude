module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual

open NumberField Neron
open scoped NNReal ENNReal

namespace PolynomialRingsNs1884

private lemma polynomial_rings_mem_lem_520 {E : Type} [Field E] (O : ValuationSubring E) {y : E}
    (hy : IsIntegral ℤ y) : y ∈ O := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hint : IsIntegral O y := by
    refine ⟨p.map (Int.castRingHom O), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpy
    exact RingHom.ext_int _ _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hz]
  exact z.2

private lemma polynomial_rings_ne_zero_lem_496 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
    (S : ι → Subring K) (hO : ∀ i (d : 𝓞 L), algebraMap L K (algebraMap (𝓞 L) L d) ∈ S i) (x : ι → K)
    (hx : ∀ i, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∀ i, algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i := by
  classical
  choose e he hm using hx
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.2 fun i _ => he i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
  have h : algebraMap L K (algebraMap (𝓞 L) L (e i * ∏ j ∈ Finset.univ.erase i, e j)) * x i =
      algebraMap L K (algebraMap (𝓞 L) L (∏ j ∈ Finset.univ.erase i, e j)) *
        (algebraMap L K (algebraMap (𝓞 L) L (e i)) * x i) := by
    simp only [map_mul]; ring
  rw [h]
  exact mul_mem (hO i _) (hm i)

section WittSubspaceWeightsNs4
variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

private lemma artin_galois_eq_lem_2908 (φ : F) (x : Fin g → F) : sum_eq_lem_32 L (-φ) x = -sum_eq_lem_32 L φ x := neg_smul _ _

private lemma artin_galois_eq_lem_1156 (c φ : F) (x : Fin g → F) : sum_eq_lem_32 L (c * φ) x = c • sum_eq_lem_32 L φ x := mul_smul _ _ _

end WittSubspaceWeightsNs4

private lemma sum_eq_lem_2016 (h_le_hyp_9956 : SchemesCurvesNs386) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g n : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) (φ : F) (x : Fin g → F) (c : Fin n → F)
    (f : Fin n → Fin g → F) (e : sum_eq_lem_32 L φ x = ∑ j, sum_eq_lem_32 L (c j) (f j)) :
    sum_eq_lem_32 L' (ψ φ) (ψ ∘ x) = ∑ j, sum_eq_lem_32 L' (ψ (c j)) (ψ ∘ f j) := by
  have := (h_le_hyp_9956 L F L' F' a ψ g (n + 1) (Fin.cons φ fun j => -c j : Fin (n + 1) → F)
    (Fin.cons x f : Fin (n + 1) → Fin g → F) h).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, artin_galois_eq_lem_2908, Finset.sum_neg_distrib, e, add_neg_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, artin_galois_eq_lem_2908, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

private lemma polynomial_rings_eq_lem_154 (h_le_hyp_9956 : SchemesCurvesNs386) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {φ φ' : F} {x x' : Fin g → F}
    (e : sum_eq_lem_32 L φ x = sum_eq_lem_32 L φ' x') : sum_eq_lem_32 L' (ψ φ) (ψ ∘ x) = sum_eq_lem_32 L' (ψ φ') (ψ ∘ x') := by
  have := sum_eq_lem_2016 h_le_hyp_9956 a ψ h φ x ![φ'] ![x'] (by simpa using e)
  simpa using this

private lemma polynomial_rings_prop_lem_138 (h_le_hyp_9956 : SchemesCurvesNs386) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a)
    (halg : letI := a.toAlgebra; Algebra.IsAlgebraic L L') (hT : ∃ T : Fin g → F, LinearRecurrenceNs4 L T) {φ φ' : F}
    {x x' : Fin g → F} (e : sum_eq_lem_32 L' (ψ φ) (ψ ∘ x) = sum_eq_lem_32 L' (ψ φ') (ψ ∘ x')) : sum_eq_lem_32 L φ x = sum_eq_lem_32 L φ' x' := by
  have := (h_le_hyp_9956 L F L' F' a ψ g 2 ![φ, -φ'] ![x, x'] h).2 halg hT (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, artin_galois_eq_lem_2908, e,
      add_neg_cancel])
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, artin_galois_eq_lem_2908] at this
  exact add_neg_eq_zero.1 this

private lemma polynomial_rings_prop_lem_298 {L : Type} [Field L] [NumberField L] (a : L →+* ArtinGaloisStruct462) :
    letI := a.toAlgebra; Algebra.IsAlgebraic L ArtinGaloisStruct462 := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

private lemma matrix_linear_ne_zero_lem_174 (h_step_hyp_48964 : MatrixLinearRelationsNs) {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} {φ : F}
    {x : Fin g → F} (hx : LinearRecurrenceNs4 ArtinGaloisStruct462 x) (hφ : φ ≠ 0) : sum_eq_lem_32 ArtinGaloisStruct462 φ x ≠ 0 := by
  have h1 : sum_eq_lem_32 ArtinGaloisStruct462 1 x ≠ 0 := ((h_step_hyp_48964 ArtinGaloisStruct462 F g x).2.1).1 hx.1
  have e : sum_eq_lem_32 ArtinGaloisStruct462 φ x = φ • sum_eq_lem_32 ArtinGaloisStruct462 1 x := by
    rw [← artin_galois_eq_lem_1156, mul_one]
  rw [e]
  exact smul_ne_zero hφ h1

private lemma polynomial_rings_eq_lem_4672 {L K E : Type} [Field L] [Field K] [Algebra L K] [Field E] [Algebra ArtinGaloisStruct462 E]
    {a : L →+* ArtinGaloisStruct462} {ψ : K →+* E} (h : SchemesCurvesNs520 a ψ) (k : L) :
    ψ (algebraMap L K k) = algebraMap ArtinGaloisStruct462 E (a k) :=
  RingHom.congr_fun h.1 k

private lemma polynomial_rings_prop_lem_958 (val_fld_5846 : AbelianHeightsValuesNs2) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (a : L →+* ArtinGaloisStruct462) (m : AbelianHeightsNs168 L K g)
    (h : ∀ σ : ArtinGaloisStruct462 →+* ℂ, 0 < m.IsCoeffNormSumEqPred (σ.comp a) ∧ m.IsCoeffNormSumEqPred (σ.comp a) < ⊤) : m.Regular2 := by
  intro s
  obtain ⟨σ, rfl⟩ := (val_fld_5846 L a).2.2.1 s
  exact h σ

private lemma abelian_heights_exists_lem_34 (h_le_hyp_11758 : ArtinGaloisNs1014) (hAB : PolynomialRingsModelNs) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra ArtinGaloisStruct462 E] {a : L →+* ArtinGaloisStruct462} {ψ : K →+* E} (hψ : SchemesCurvesNs520 a ψ) {g : ℕ}
    {φ : E} {x : Fin g → E} (hx : LinearRecurrenceNs4 ArtinGaloisStruct462 x) (hφ : φ ≠ 0) (hr : φ ∈ Set.range ψ)
    (hrx : ∀ j, x j ∈ Set.range ψ) :
    ∃ (φ' : K) (x' : Fin g → K) (m : AbelianHeightsNs168 L K g), ψ φ' = φ ∧ ψ ∘ x' = x ∧ LinearRecurrenceNs4 L x' ∧
      m.sum_eq_lem_32 = sum_eq_lem_32 L φ' x' ∧ ∀ σ : ArtinGaloisStruct462 →+* ℂ, m.IsCoeffNormSumEqPred (σ.comp a) = IsCoeffEqPred6 σ φ x := by
  obtain ⟨φ', rfl⟩ := hr
  choose x' hx' using hrx
  obtain rfl : ψ ∘ x' = x := funext hx'
  have hB := hAB L K E a ψ hψ g φ' x'
  have hxL : LinearRecurrenceNs4 L x' := hB.1.2 hx
  have hφ' : φ' ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨m, hc, matrix_linear_eq_lem_10524⟩ := ((h_le_hyp_11758 L K g).2 φ' x' hxL hφ').1
  have h_step_hyp_46074 : (fun j => (m.coord j : K)) = x' := funext matrix_linear_eq_lem_10524
  refine ⟨φ', x', m, rfl, rfl, hxL, ?_, fun σ => ?_⟩
  · simp only [AbelianHeightsNs168.sum_eq_lem_32, sum_eq_lem_32, hc, matrix_linear_eq_lem_10524]
  · rw [hB.2 hxL hφ' σ, ← ((h_le_hyp_11758 L K g).1 m).2 (σ.comp a), hc, h_step_hyp_46074]

private lemma coeff_eq_lem_738 (h_le_hyp_11758 : ArtinGaloisNs1014) (hAB : PolynomialRingsModelNs) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra ArtinGaloisStruct462 E] {a : L →+* ArtinGaloisStruct462} {ψ : K →+* E} (hψ : SchemesCurvesNs520 a ψ) {g : ℕ}
    (m : AbelianHeightsNs168 L K g) (hm : m.Regular2) : LinearRecurrenceNs (ψ (m.coeff : K)) (ψ ∘ fun j => (m.coord j : K)) := by
  have hb : LinearRecurrenceNs4 L (fun j => (m.coord j : K)) := ((h_le_hyp_11758 L K g).1 m).1
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hB := hAB L K E a ψ hψ g (m.coeff : K) (fun j => (m.coord j : K))
  refine ⟨hB.1.1 hb, (map_ne_zero ψ).2 coeff_ne_zero_of_val_lem, fun σ => ?_⟩
  rw [hB.2 hb coeff_ne_zero_of_val_lem σ, ((h_le_hyp_11758 L K g).1 m).2]
  exact hm _

private lemma polynomial_rings_ne_zero_lem_384 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma polynomial_rings_ne_zero_lem_204 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma polynomial_rings_mem_lem_164 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2


private lemma polynomial_rings_prop_of_mvpoly_poly_lem_58 (h_le_hyp_9956 : SchemesCurvesNs386) (h_step_hyp_31332 : IsMvpolyPolyMatrixExistsPred124) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hS : Siegel τ) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (hcone : IsMvpolyPolyPropPred40 L i τ M F ρ) {E : Type} [Field E]
    [Algebra ArtinGaloisStruct462 E] {a : L →+* ArtinGaloisStruct462} {ψ : mvpolyPolyDef_804 hM ρ →+* E} (polynomial_rings_eq_lem_148 : SchemesCurvesNs520 a ψ)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g)
    (h_mem_hyp_2074 : ∀ b, ∃ (n : ℕ) (A : Fin n → mvpolyPolyDef_804 hM ρ) (I : Fin n → Fin g → CoreArithmeticNs3768 g M),
      (∀ j, A j ∈ mvpolyPolyDef_1234 hM ρ b) ∧
        m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ) = ∑ j, A j • mvpolyPolyDef_510 hM ρ b (I j)) :
    CombinatoricsGraphNs90 (ψ (m.coeff : mvpolyPolyDef_804 hM ρ)) (ψ ∘ fun j => (m.coord j : mvpolyPolyDef_804 hM ρ)) := by
  classical
  choose n A I hA sumDef_264 using h_mem_hyp_2074
  have hO : ∀ b (d : 𝓞 L), algebraMap L (mvpolyPolyDef_804 hM ρ) (algebraMap (𝓞 L) L d) ∈
      mvpolyPolyDef_552 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hmul : ∀ p : Σ b, Fin (n b), ∃ d : 𝓞 L, d ≠ 0 ∧
      algebraMap L _ (algebraMap (𝓞 L) L d) * A p.1 p.2 ∈ mvpolyPolyDef_552 hM ρ p.1 := by
    rintro ⟨b, j⟩
    refine polynomial_rings_ne_zero_lem_204 _ (hO b) ?_ (hA b j)
    rintro k (hk | ⟨c, rfl⟩)
    · obtain ⟨d, hd, hint⟩ := polynomial_rings_ne_zero_lem_384 hk
      exact ⟨d, hd, Subring.subset_closure (Or.inl hint)⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, map_one, one_mul]
      exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  obtain ⟨D, hD, h_eq_hyp_8532⟩ := polynomial_rings_ne_zero_lem_496 (fun p : Σ b, Fin (n b) => mvpolyPolyDef_552 hM ρ p.1)
    (fun p => hO p.1) (fun p => A p.1 p.2) hmul
  have hD' : algebraMap (𝓞 L) L D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  refine ⟨a (algebraMap (𝓞 L) L D), Finset.univ.image fun b =>
    (Finset.univ.image fun c => ψ (IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b)) ∪
      Finset.univ.image fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
    (map_ne_zero a).2 hD', fun O => ?_, fun S hS => ?_⟩
  · have hV : ∀ d : 𝓞 L, algebraMap L _ (algebraMap (𝓞 L) L d) ∈ O.comap ψ := fun d =>
      ValuationSubring.mem_comap.2 (polynomial_rings_mem_lem_520 O
        ((NumberField.RingOfIntegers.isIntegral_coe d).map (ψ.comp (algebraMap L _)).toIntAlgHom))
    obtain ⟨b, hb⟩ := h_step_hyp_31332 g M hM τ hS L i F ρ hcone (O.comap ψ)
    have hle : mvpolyPolyDef_552 hM ρ b ≤ (O.comap ψ).toSubring :=
      Subring.closure_le.2 (Set.union_subset (fun k hk => polynomial_rings_mem_lem_164 _ hV hk)
        (by rintro _ ⟨c, rfl⟩; exact hb c))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hb c)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hle (h_eq_hyp_8532 ⟨b, j⟩))
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨n b, fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
      fun j k => ψ (IsDiffMatrixMatrixEventuallyPred hM ρ (I b j k) / IsDiffMatrixMatrixEventuallyPred hM ρ b), fun j =>
        ⟨Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
          fun k => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩, ?_⟩
    have e₀ : sum_eq_lem_32 L (algebraMap L (mvpolyPolyDef_804 hM ρ) (algebraMap (𝓞 L) L D) *
        (m.coeff : mvpolyPolyDef_804 hM ρ)) (fun j => (m.coord j : mvpolyPolyDef_804 hM ρ)) =
        ∑ j, sum_eq_lem_32 L (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j)
          fun k => IsDiffMatrixMatrixEventuallyPred hM ρ (I b j k) / IsDiffMatrixMatrixEventuallyPred hM ρ b := by
      have e : sum_eq_lem_32 L (m.coeff : mvpolyPolyDef_804 hM ρ) (fun j => (m.coord j : mvpolyPolyDef_804 hM ρ)) =
          m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ) := by
        rfl
      rw [artin_galois_eq_lem_1156, e, sumDef_264 b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [artin_galois_eq_lem_1156]; rfl
    have e₁ := sum_eq_lem_2016 h_le_hyp_9956 a ψ polynomial_rings_eq_lem_148.1 _ _ _ _ e₀
    rw [map_mul, polynomial_rings_eq_lem_4672 polynomial_rings_eq_lem_148] at e₁
    exact e₁

end PolynomialRingsNs1884

open PolynomialRingsNs1884 in
public theorem polynomial_rings_eq_lem_5358 : IsCoreArithmeticEqPred2352 := by
  intro h_step_hyp_48964 h_le_hyp_9956 h_le_hyp_11758 hAB val_fld_5846 h_mem_hyp_3310 h_step_hyp_16080 h_step_hyp_21180 hSA hCS h_step_hyp_31332
  unfold IsMvpolyPolyMatrixExistsPred122 at h_step_hyp_16080
  unfold IsMvpolyPolyMatrixExistsPred114 at h_step_hyp_21180
  unfold IsMvpolyPolyMatrixExistsPred108 at hSA
  unfold IsMvpolyPolyMatrixExistsPred152 at hCS
  choose M₁ hM₁ h_step_hyp_16080 using h_step_hyp_16080
  choose M₂ hM₂ h_step_hyp_21180 using h_step_hyp_21180
  choose M₃ h_eq_hyp_1848 hSA using hSA
  choose M₄ h_eq_hyp_1144 hCS using hCS
  refine ⟨fun g => M₁ g * M₂ g * M₃ g * M₄ g,
    fun g => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hM₁ g) (hM₂ g)) (h_eq_hyp_1848 g)) (h_eq_hyp_1144 g), ?_⟩
  intro _ g M hM τ hE hτ E _ _ t ht hg hdvd
  have hS : Siegel τ := hτ.1
  have d₁ : M₁ g ∣ M := dvd_trans ⟨M₂ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₂ : M₂ g ∣ M := dvd_trans ⟨M₁ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₃ : M₃ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₄ g, by ring⟩ hdvd
  have h_step_hyp_28846 : M₄ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₃ g, by ring⟩ hdvd
  obtain ⟨L₀, _, _, a₀, y₀, F₀, _, _, ρ₀, h_eq_hyp_6376, hy₀, h_norm_hyp_150, h_step_hyp_58966, h_step_hyp_37076, h_mem_hyp_2154, -, -⟩ :=
    h_mem_hyp_3310 g M hM τ hE hτ E t ht hg ∅
  obtain ⟨m₀, hm₀⟩ := h_step_hyp_16080 g M hM d₁ τ hS L₀ _ y₀ hy₀ h_norm_hyp_150 h_step_hyp_58966 F₀ ρ₀ h_step_hyp_37076
  obtain ⟨φ₀, x₀, h_step_hyp_5898, h_step_hyp_9806⟩ : ∃ (φ₀ : E) (x₀ : Fin g → E), LinearRecurrenceNs φ₀ x₀ ∧ CombinatoricsGraphNs90 φ₀ x₀ :=
    ⟨_, _, coeff_eq_lem_738 h_le_hyp_11758 hAB h_mem_hyp_2154 m₀ hm₀,
      polynomial_rings_prop_of_mvpoly_poly_lem_58 h_le_hyp_9956 h_step_hyp_31332 hM hS h_step_hyp_37076 h_mem_hyp_2154 m₀ (hCS g M hM h_step_hyp_28846 τ hS L₀ _ y₀ hy₀ F₀ ρ₀ h_step_hyp_37076 m₀ hm₀)⟩
  refine ⟨φ₀, x₀, h_step_hyp_5898, h_step_hyp_9806, fun φ x => ⟨fun hreg => ?_, fun c hx hφ he σ => ?_⟩⟩
  · classical
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, h_step_hyp_57284, h_step_hyp_9032, h_closed_hyp_6, hS₁, -⟩ :=
      h_mem_hyp_3310 g M hM τ hE hτ E t ht hg (insert φ (insert φ₀ (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', -, hm, matrix_linear_mem_lem_2736⟩ :=
      abelian_heights_exists_lem_34 h_le_hyp_11758 hAB h_closed_hyp_6 hreg.1 hreg.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨h_step_hyp_61122, x₀', m', h_step_hyp_24604, h_step_hyp_14928, -, hm', h_le_hyp_3608⟩ :=
      abelian_heights_exists_lem_34 h_le_hyp_11758 hAB h_closed_hyp_6 h_step_hyp_5898.1 h_step_hyp_5898.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r : m.Regular2 := polynomial_rings_prop_lem_958 val_fld_5846 a₁ m fun σ => by rw [matrix_linear_mem_lem_2736]; exact hreg.2.2 σ
    have r' : m'.Regular2 := polynomial_rings_prop_lem_958 val_fld_5846 a₁ m' fun σ => by rw [h_le_hyp_3608]; exact h_step_hyp_5898.2.2 σ
    obtain ⟨k, -, hk⟩ := h_step_hyp_21180 g M hM d₂ τ hS L₁ _ y₁ hy₁ hζ₁ h_step_hyp_57284 F₁ ρ₁ h_step_hyp_9032 m m' r r'
    refine ⟨a₁ k, ?_⟩
    rw [hm, hm', ← artin_galois_eq_lem_1156] at hk
    have := polynomial_rings_eq_lem_154 h_le_hyp_9956 a₁ ψ₁ h_closed_hyp_6.1 hk
    rwa [hφ', hx', map_mul, h_step_hyp_14928, polynomial_rings_eq_lem_4672 h_closed_hyp_6, h_step_hyp_24604] at this
  · classical
    have hc : c ≠ 0 := by
      rintro rfl
      apply matrix_linear_ne_zero_lem_174 h_step_hyp_48964 hx hφ
      rw [he, map_zero, zero_mul]
      exact zero_smul _ _
    have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ σ : ArtinGaloisStruct462 →+* ℂ, IsCoeffEqPred6 σ (algebraMap ArtinGaloisStruct462 E c * φ₀) x₀ =
        (‖σ c‖₊ : ℝ≥0∞) ^ 2 * IsCoeffEqPred6 σ φ₀ x₀ :=
      fun σ => ((h_le_hyp_11758 ArtinGaloisStruct462 E g).2 _ _ h_step_hyp_5898.1 h_step_hyp_5898.2.1).2 σ c hc
    have hc0 : algebraMap ArtinGaloisStruct462 E c * φ₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) h_step_hyp_5898.2.1
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, h_step_hyp_57284, h_step_hyp_9032, h_closed_hyp_6, hS₁, -⟩ :=
      h_mem_hyp_3310 g M hM τ hE hτ E t ht hg
        (insert φ (insert (algebraMap ArtinGaloisStruct462 E c * φ₀) (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', h_step_hyp_25058, hm, matrix_linear_mem_lem_2736⟩ :=
      abelian_heights_exists_lem_34 h_le_hyp_11758 hAB h_closed_hyp_6 hx hφ (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨u, x₀', m', hu, h_step_hyp_14928, -, hm', h_le_hyp_3608⟩ :=
      abelian_heights_exists_lem_34 h_le_hyp_11758 hAB h_closed_hyp_6 h_step_hyp_5898.1 hc0 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r' : m'.Regular2 := polynomial_rings_prop_lem_958 val_fld_5846 a₁ m' fun σ' => by
      rw [h_le_hyp_3608, nat_deg_eq_of_mvpoly_poly_lem_12]
      have h1 : (‖σ' c‖₊ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 ((map_ne_zero σ').2 hc))
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ h1) (h_step_hyp_5898.2.2 σ').1.ne',
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (h_step_hyp_5898.2.2 σ').2⟩
    have h_step_hyp_50286 : m.PolynomialRingsStruct188 m' := by
      show m.sum_eq_lem_32 = m'.sum_eq_lem_32
      rw [hm, hm']
      refine polynomial_rings_prop_lem_138 h_le_hyp_9956 a₁ ψ₁ h_closed_hyp_6.1 (polynomial_rings_prop_lem_298 a₁) ⟨x', h_step_hyp_25058⟩ ?_
      rw [hφ', hx', hu, h_step_hyp_14928]
      exact he
    have h_mem_hyp_368 := hSA g M hM d₃ τ hS L₁ _ y₁ hy₁ hζ₁ h_step_hyp_57284 F₁ ρ₁ h_step_hyp_9032 m m' r' h_step_hyp_50286 (σ.comp a₁)
    rw [← nat_deg_eq_of_mvpoly_poly_lem_12 σ, ← matrix_linear_mem_lem_2736, ← h_le_hyp_3608, h_mem_hyp_368]

end Arithmetic2.AbelianHeights.Dual
