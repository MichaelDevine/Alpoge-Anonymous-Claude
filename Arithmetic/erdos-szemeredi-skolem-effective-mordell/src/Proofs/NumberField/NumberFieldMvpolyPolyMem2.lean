module
public import Proofs.General.AuxLemmas259

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual

open NumberField AuxNs4886
open scoped NNReal ENNReal

namespace AuxNs5633

private lemma aux_mem_lem_2234 {E : Type} [Field E] (O : ValuationSubring E) {y : E}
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

private lemma alg_hom_ne_zero_of_number_field_subring_lem_2 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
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

section AuxNs5246
variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

private lemma aux_eq_lem_4813 (φ : F) (x : Fin g → F) : aux_sym_198 L (-φ) x = -aux_sym_198 L φ x := neg_smul _ _

private lemma aux_lem_3844 (c φ : F) (x : Fin g → F) : aux_sym_198 L (c * φ) x = c • aux_sym_198 L φ x := mul_smul _ _ _

end AuxNs5246

private lemma sum_eq_of_ring_hom_alg_hom_lem_3 (h_step_35481 : AuxNs2730) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g n : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) (φ : F) (x : Fin g → F) (c : Fin n → F)
    (f : Fin n → Fin g → F) (e : aux_sym_198 L φ x = ∑ j, aux_sym_198 L (c j) (f j)) :
    aux_sym_198 L' (ψ φ) (ψ ∘ x) = ∑ j, aux_sym_198 L' (ψ (c j)) (ψ ∘ f j) := by
  have := (h_step_35481 L F L' F' a ψ g (n + 1) (Fin.cons φ fun j => -c j : Fin (n + 1) → F)
    (Fin.cons x f : Fin (n + 1) → Fin g → F) h).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, aux_eq_lem_4813, Finset.sum_neg_distrib, e, add_neg_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, aux_eq_lem_4813, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

private lemma eq_of_ring_hom_alg_hom_lem (h_step_35481 : AuxNs2730) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {φ φ' : F} {x x' : Fin g → F}
    (e : aux_sym_198 L φ x = aux_sym_198 L φ' x') : aux_sym_198 L' (ψ φ) (ψ ∘ x) = aux_sym_198 L' (ψ φ') (ψ ∘ x') := by
  have := sum_eq_of_ring_hom_alg_hom_lem_3 h_step_35481 a ψ h φ x ![φ'] ![x'] (by simpa using e)
  simpa using this

private lemma eq_of_ring_hom_alg_hom_lem_8 (h_step_35481 : AuxNs2730) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a)
    (halg : letI := a.toAlgebra; Algebra.IsAlgebraic L L') (hT : ∃ T : Fin g → F, AuxNs146 L T) {φ φ' : F}
    {x x' : Fin g → F} (e : aux_sym_198 L' (ψ φ) (ψ ∘ x) = aux_sym_198 L' (ψ φ') (ψ ∘ x')) : aux_sym_198 L φ x = aux_sym_198 L φ' x' := by
  have := (h_step_35481 L F L' F' a ψ g 2 ![φ, -φ'] ![x, x'] h).2 halg hT (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aux_eq_lem_4813, e,
      add_neg_cancel])
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, aux_eq_lem_4813] at this
  exact add_neg_eq_zero.1 this

private lemma of_number_field_ring_hom_lem_2 {L : Type} [Field L] [NumberField L] (a : L →+* aux_sym_7787) :
    letI := a.toAlgebra; Algebra.IsAlgebraic L aux_sym_7787 := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L aux_sym_7787 := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

private lemma aux_ne_zero_lem_216 (h_step_43326 : AuxNs1400) {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} {φ : F}
    {x : Fin g → F} (hx : AuxNs146 aux_sym_7787 x) (hφ : φ ≠ 0) : aux_sym_198 aux_sym_7787 φ x ≠ 0 := by
  have h1 : aux_sym_198 aux_sym_7787 1 x ≠ 0 := ((h_step_43326 aux_sym_7787 F g x).2.1).1 hx.1
  have e : aux_sym_198 aux_sym_7787 φ x = φ • aux_sym_198 aux_sym_7787 1 x := by
    rw [← aux_lem_3844, mul_one]
  rw [e]
  exact smul_ne_zero hφ h1

private lemma alg_hom_eq_of_ring_hom_lem_7 {L K E : Type} [Field L] [Field K] [Algebra L K] [Field E] [Algebra aux_sym_7787 E]
    {a : L →+* aux_sym_7787} {ψ : K →+* E} (h : AuxNs3603 a ψ) (k : L) :
    ψ (algebraMap L K k) = algebraMap aux_sym_7787 E (a k) :=
  RingHom.congr_fun h.1 k

private lemma of_number_field_ring_hom_lem_11 (aux_sym_9614 : AuxNs3966) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (a : L →+* aux_sym_7787) (m : AuxNs1953 L K g)
    (h : ∀ σ : aux_sym_7787 →+* ℂ, 0 < m.integralRingHomAlgHomDef (σ.comp a) ∧ m.integralRingHomAlgHomDef (σ.comp a) < ⊤) : m.AuxNs315 := by
  intro s
  obtain ⟨σ, rfl⟩ := (aux_sym_9614 L a).2.2.1 s
  exact h σ

private lemma aux_lem_5303 (h_step_42221 : AuxNs2346) (hAB : AuxNs1853) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra aux_sym_7787 E] {a : L →+* aux_sym_7787} {ψ : K →+* E} (hψ : AuxNs3603 a ψ) {g : ℕ}
    {φ : E} {x : Fin g → E} (hx : AuxNs146 aux_sym_7787 x) (hφ : φ ≠ 0) (hr : φ ∈ Set.range ψ)
    (hrx : ∀ j, x j ∈ Set.range ψ) :
    ∃ (φ' : K) (x' : Fin g → K) (m : AuxNs1953 L K g), ψ φ' = φ ∧ ψ ∘ x' = x ∧ AuxNs146 L x' ∧
      m.aux_sym_198 = aux_sym_198 L φ' x' ∧ ∀ σ : aux_sym_7787 →+* ℂ, m.integralRingHomAlgHomDef (σ.comp a) = ringHomComplexEnnrealDef σ φ x := by
  obtain ⟨φ', rfl⟩ := hr
  choose x' hx' using hrx
  obtain rfl : ψ ∘ x' = x := funext hx'
  have hB := hAB L K E a ψ hψ g φ' x'
  have hxL : AuxNs146 L x' := hB.1.2 hx
  have hφ' : φ' ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨m, hc, aux_sym_8282⟩ := ((h_step_42221 L K g).2 φ' x' hxL hφ').1
  have h_step_40667 : (fun j => (m.coord j : K)) = x' := funext aux_sym_8282
  refine ⟨φ', x', m, rfl, rfl, hxL, ?_, fun σ => ?_⟩
  · simp only [AuxNs1953.aux_sym_198, aux_sym_198, hc, aux_sym_8282]
  · rw [hB.2 hxL hφ' σ, ← ((h_step_42221 L K g).1 m).2 (σ.comp a), hc, h_step_40667]

private lemma coeff_of_number_field_ring_hom_lem (h_step_42221 : AuxNs2346) (hAB : AuxNs1853) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra aux_sym_7787 E] {a : L →+* aux_sym_7787} {ψ : K →+* E} (hψ : AuxNs3603 a ψ) {g : ℕ}
    (m : AuxNs1953 L K g) (hm : m.AuxNs315) : AuxNs19 (ψ (m.coeff : K)) (ψ ∘ fun j => (m.coord j : K)) := by
  have hb : AuxNs146 L (fun j => (m.coord j : K)) := ((h_step_42221 L K g).1 m).1
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hB := hAB L K E a ψ hψ g (m.coeff : K) (fun j => (m.coord j : K))
  refine ⟨hB.1.1 hb, (map_ne_zero ψ).2 aux_sym_8036, fun σ => ?_⟩
  rw [hB.2 hb aux_sym_8036 σ, ((h_step_42221 L K g).1 m).2]
  exact hm _

private lemma alg_hom_ne_zero_of_number_field_lem {L K : Type} [Field L] [NumberField L]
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

private lemma alg_hom_ne_zero_of_number_field_subring_lem {L K : Type} [Field L] [NumberField L]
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

private lemma aux_mem_lem_663 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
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


private lemma of_mvpoly_lem_23 (h_step_35481 : AuxNs2730) (h_step_27643 : mvpolyMatrixRingHomDef_25) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hS : AuxNs1421 τ) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (hcone : mvpolyMatrixRingHomDef_8 L i τ M F ρ) {E : Type} [Field E]
    [Algebra aux_sym_7787 E] {a : L →+* aux_sym_7787} {ψ : intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* E} (aux_sym_446 : AuxNs3603 a ψ)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g)
    (h_step_26873 : ∀ b, ∃ (n : ℕ) (A : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (I : Fin n → Fin g → aux_sym_10374 g M),
      (∀ j, A j ∈ aux_sym_9361 hM ρ b) ∧
        m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) = ∑ j, A j • kaehlerMvpolyAlgHomDef hM ρ b (I j)) :
    AuxNs769 (ψ (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (ψ ∘ fun j => (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) := by
  classical
  choose n A I hA aux_sym_4336 using h_step_26873
  have hO : ∀ b (d : 𝓞 L), algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (algebraMap (𝓞 L) L d) ∈
      numberFieldMvpolyAlgHomDef_5 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hmul : ∀ p : Σ b, Fin (n b), ∃ d : 𝓞 L, d ≠ 0 ∧
      algebraMap L _ (algebraMap (𝓞 L) L d) * A p.1 p.2 ∈ numberFieldMvpolyAlgHomDef_5 hM ρ p.1 := by
    rintro ⟨b, j⟩
    refine alg_hom_ne_zero_of_number_field_subring_lem _ (hO b) ?_ (hA b j)
    rintro k (hk | ⟨c, rfl⟩)
    · obtain ⟨d, hd, hint⟩ := alg_hom_ne_zero_of_number_field_lem hk
      exact ⟨d, hd, Subring.subset_closure (Or.inl hint)⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, map_one, one_mul]
      exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  obtain ⟨D, hD, h_step_48837⟩ := alg_hom_ne_zero_of_number_field_subring_lem_2 (fun p : Σ b, Fin (n b) => numberFieldMvpolyAlgHomDef_5 hM ρ p.1)
    (fun p => hO p.1) (fun p => A p.1 p.2) hmul
  have hD' : algebraMap (𝓞 L) L D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  refine ⟨a (algebraMap (𝓞 L) L D), Finset.univ.image fun b =>
    (Finset.univ.image fun c => ψ (auxDef_13540 hM ρ c / auxDef_13540 hM ρ b)) ∪
      Finset.univ.image fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
    (map_ne_zero a).2 hD', fun O => ?_, fun S hS => ?_⟩
  · have hV : ∀ d : 𝓞 L, algebraMap L _ (algebraMap (𝓞 L) L d) ∈ O.comap ψ := fun d =>
      ValuationSubring.mem_comap.2 (aux_mem_lem_2234 O
        ((NumberField.RingOfIntegers.isIntegral_coe d).map (ψ.comp (algebraMap L _)).toIntAlgHom))
    obtain ⟨b, hb⟩ := h_step_27643 g M hM τ hS L i F ρ hcone (O.comap ψ)
    have hle : numberFieldMvpolyAlgHomDef_5 hM ρ b ≤ (O.comap ψ).toSubring :=
      Subring.closure_le.2 (Set.union_subset (fun k hk => aux_mem_lem_663 _ hV hk)
        (by rintro _ ⟨c, rfl⟩; exact hb c))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hb c)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hle (h_step_48837 ⟨b, j⟩))
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨n b, fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
      fun j k => ψ (auxDef_13540 hM ρ (I b j k) / auxDef_13540 hM ρ b), fun j =>
        ⟨Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
          fun k => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩, ?_⟩
    have e₀ : aux_sym_198 L (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (algebraMap (𝓞 L) L D) *
        (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (fun j => (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) =
        ∑ j, aux_sym_198 L (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j)
          fun k => auxDef_13540 hM ρ (I b j k) / auxDef_13540 hM ρ b := by
      have e : aux_sym_198 L (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (fun j => (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) =
          m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) := by
        rfl
      rw [aux_lem_3844, e, aux_sym_4336 b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aux_lem_3844]; rfl
    have e₁ := sum_eq_of_ring_hom_alg_hom_lem_3 h_step_35481 a ψ aux_sym_446.1 _ _ _ _ e₀
    rw [map_mul, alg_hom_eq_of_ring_hom_lem_7 aux_sym_446] at e₁
    exact e₁

end AuxNs5633

open AuxNs5633 in
public theorem aux_lem_24007 : auxDef_11081 := by
  intro h_step_43326 h_step_35481 h_step_42221 hAB aux_sym_9614 h_step_43054 h_step_14193 h_step_18731 hSA hCS h_step_27643
  unfold numberFieldMvpolyMatrixDef_47 at h_step_14193
  unfold numberFieldMvpolyMatrixDef_43 at h_step_18731
  unfold numberFieldMvpolyMatrixDef_40 at hSA
  unfold numberFieldMvpolyMatrixDef_55 at hCS
  choose M₁ hM₁ h_step_14193 using h_step_14193
  choose M₂ hM₂ h_step_18731 using h_step_18731
  choose M₃ h_step_10582 hSA using hSA
  choose M₄ h_step_6531 hCS using hCS
  refine ⟨fun g => M₁ g * M₂ g * M₃ g * M₄ g,
    fun g => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hM₁ g) (hM₂ g)) (h_step_10582 g)) (h_step_6531 g), ?_⟩
  intro _ g M hM τ hE hτ E _ _ t ht hg hdvd
  have hS : AuxNs1421 τ := hτ.1
  have d₁ : M₁ g ∣ M := dvd_trans ⟨M₂ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₂ : M₂ g ∣ M := dvd_trans ⟨M₁ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₃ : M₃ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₄ g, by ring⟩ hdvd
  have h_step_25487 : M₄ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₃ g, by ring⟩ hdvd
  obtain ⟨L₀, _, _, a₀, y₀, F₀, _, _, ρ₀, h_step_36782, hy₀, h_step_48321, h_step_52190, h_step_32747, h_step_27967, -, -⟩ :=
    h_step_43054 g M hM τ hE hτ E t ht hg ∅
  obtain ⟨m₀, hm₀⟩ := h_step_14193 g M hM d₁ τ hS L₀ _ y₀ hy₀ h_step_48321 h_step_52190 F₀ ρ₀ h_step_32747
  obtain ⟨φ₀, x₀, h_step_5172, h_step_8631⟩ : ∃ (φ₀ : E) (x₀ : Fin g → E), AuxNs19 φ₀ x₀ ∧ AuxNs769 φ₀ x₀ :=
    ⟨_, _, coeff_of_number_field_ring_hom_lem h_step_42221 hAB h_step_27967 m₀ hm₀,
      of_mvpoly_lem_23 h_step_35481 h_step_27643 hM hS h_step_32747 h_step_27967 m₀ (hCS g M hM h_step_25487 τ hS L₀ _ y₀ hy₀ F₀ ρ₀ h_step_32747 m₀ hm₀)⟩
  refine ⟨φ₀, x₀, h_step_5172, h_step_8631, fun φ x => ⟨fun hreg => ?_, fun c hx hφ he σ => ?_⟩⟩
  · classical
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, h_step_50696, h_step_7945, h_step_2569, hS₁, -⟩ :=
      h_step_43054 g M hM τ hE hτ E t ht hg (insert φ (insert φ₀ (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', -, hm, aux_sym_10627⟩ :=
      aux_lem_5303 h_step_42221 hAB h_step_2569 hreg.1 hreg.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨h_step_54079, x₀', m', h_step_21780, h_step_13169, -, hm', h_step_13095⟩ :=
      aux_lem_5303 h_step_42221 hAB h_step_2569 h_step_5172.1 h_step_5172.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r : m.AuxNs315 := of_number_field_ring_hom_lem_11 aux_sym_9614 a₁ m fun σ => by rw [aux_sym_10627]; exact hreg.2.2 σ
    have r' : m'.AuxNs315 := of_number_field_ring_hom_lem_11 aux_sym_9614 a₁ m' fun σ => by rw [h_step_13095]; exact h_step_5172.2.2 σ
    obtain ⟨k, -, hk⟩ := h_step_18731 g M hM d₂ τ hS L₁ _ y₁ hy₁ hζ₁ h_step_50696 F₁ ρ₁ h_step_7945 m m' r r'
    refine ⟨a₁ k, ?_⟩
    rw [hm, hm', ← aux_lem_3844] at hk
    have := eq_of_ring_hom_alg_hom_lem h_step_35481 a₁ ψ₁ h_step_2569.1 hk
    rwa [hφ', hx', map_mul, h_step_13169, alg_hom_eq_of_ring_hom_lem_7 h_step_2569, h_step_21780] at this
  · classical
    have hc : c ≠ 0 := by
      rintro rfl
      apply aux_ne_zero_lem_216 h_step_43326 hx hφ
      rw [he, map_zero, zero_mul]
      exact zero_smul _ _
    have aux_sym_3318 : ∀ σ : aux_sym_7787 →+* ℂ, ringHomComplexEnnrealDef σ (algebraMap aux_sym_7787 E c * φ₀) x₀ =
        (‖σ c‖₊ : ℝ≥0∞) ^ 2 * ringHomComplexEnnrealDef σ φ₀ x₀ :=
      fun σ => ((h_step_42221 aux_sym_7787 E g).2 _ _ h_step_5172.1 h_step_5172.2.1).2 σ c hc
    have hc0 : algebraMap aux_sym_7787 E c * φ₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) h_step_5172.2.1
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, h_step_50696, h_step_7945, h_step_2569, hS₁, -⟩ :=
      h_step_43054 g M hM τ hE hτ E t ht hg
        (insert φ (insert (algebraMap aux_sym_7787 E c * φ₀) (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', h_step_22186, hm, aux_sym_10627⟩ :=
      aux_lem_5303 h_step_42221 hAB h_step_2569 hx hφ (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨u, x₀', m', hu, h_step_13169, -, hm', h_step_13095⟩ :=
      aux_lem_5303 h_step_42221 hAB h_step_2569 h_step_5172.1 hc0 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r' : m'.AuxNs315 := of_number_field_ring_hom_lem_11 aux_sym_9614 a₁ m' fun σ' => by
      rw [h_step_13095, aux_sym_3318]
      have h1 : (‖σ' c‖₊ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 ((map_ne_zero σ').2 hc))
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ h1) (h_step_5172.2.2 σ').1.ne',
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (h_step_5172.2.2 σ').2⟩
    have h_step_44515 : m.auxDef_5676 m' := by
      show m.aux_sym_198 = m'.aux_sym_198
      rw [hm, hm']
      refine eq_of_ring_hom_alg_hom_lem_8 h_step_35481 a₁ ψ₁ h_step_2569.1 (of_number_field_ring_hom_lem_2 a₁) ⟨x', h_step_22186⟩ ?_
      rw [hφ', hx', hu, h_step_13169]
      exact he
    have h_step_4221 := hSA g M hM d₃ τ hS L₁ _ y₁ hy₁ hζ₁ h_step_50696 F₁ ρ₁ h_step_7945 m m' r' h_step_44515 (σ.comp a₁)
    rw [← aux_sym_3318 σ, ← aux_sym_10627, ← h_step_13095, h_step_4221]

end aux_sym_5167.aux_sym_6953.Dual
