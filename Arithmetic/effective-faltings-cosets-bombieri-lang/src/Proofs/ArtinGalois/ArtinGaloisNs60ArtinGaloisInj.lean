module
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs60
open NumberField Height Module AbcStatement MvPolynomial

private theorem artin_galois_prop_of_inj_lem_42 {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A L]
    [Algebra B L] (f : A →+* B) (hf : Function.Injective f) (hc : ∀ a, algebraMap B L (f a) = algebraMap A L a)
    {x : L} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  have hcomp : (algebraMap B L).comp f = algebraMap A L := RingHom.ext hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpx]

private theorem artin_galois_prop_lem_802 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {E₁ : IntermediateField ℚ L}
    {E₂ : IntermediateField κ L} (h : ∀ x ∈ E₁, x ∈ E₂) {y : L} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  artin_galois_prop_of_inj_lem_42
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem artin_galois_prop_lem_1058 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S : Subalgebra κ L}
    {E : IntermediateField ℚ L} (h : ∀ x ∈ S, x ∈ E) {y : L} (hy : IsAlgebraic S y) : IsAlgebraic E y :=
  artin_galois_prop_of_inj_lem_42
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem artin_galois_prop_lem_2762 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S U : Set L}
    (hS : ∀ x ∈ S, x ∈ Set.range (algebraMap κ L) ∨ x ∈ U) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ S) y) : IsAlgebraic (IntermediateField.adjoin κ U) y := by
  have hsub : ∀ x ∈ IntermediateField.adjoin ℚ S, x ∈ IntermediateField.adjoin κ U := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin ℚ S).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin κ U).toSubfield)).mpr ?_ hx'
    rintro _ (⟨q, rfl⟩ | hxS)
    · show algebraMap ℚ L q ∈ IntermediateField.adjoin κ U
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · rcases hS _ hxS with ⟨a, rfl⟩ | hU
      · exact IntermediateField.algebraMap_mem _ a
      · exact IntermediateField.subset_adjoin _ _ hU
  exact artin_galois_prop_lem_802 hsub hy

private theorem discr_log_abs_lt_lem {P : Pair} (𝒰 : Frames2 P) : IntermediateField.adjoin ℚ (Set.range 𝒰.gen) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← P.adjoin_x, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩

private theorem discr_log_abs_le_lem_2 (F : Type) [Field F] [NumberField F] : 0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem artin_galois_lt_lem_862 {P : Pair} {𝒰 : Frames2 P} {ε ρ : ℝ} (hρ : 0 < ρ) {F : Type} [Field F]
    [NumberField F] {z : CoreArithmeticNs62 P.K F} (core_arithmetic_eq_lem_15176 : 𝒰.IsMvpolyPolyLogHeightExistsPred58 ε ρ z) : 0 < tensorLiouvilleDef_6 P z :=
  pos_of_mul_pos_right ((discr_log_abs_le_lem_2 F).trans_le core_arithmetic_eq_lem_15176.1) hρ.le

private theorem artin_galois_prop_lem_690 {P : Pair} {𝒰 : Frames2 P} {ε ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') {F : Type}
    [Field F] [NumberField F] {z : CoreArithmeticNs62 P.K F} (core_arithmetic_eq_lem_15176 : 𝒰.IsMvpolyPolyLogHeightExistsPred58 ε ρ z) : 𝒰.IsMvpolyPolyLogHeightExistsPred58 ε ρ' z :=
  ⟨core_arithmetic_eq_lem_15176.1.trans (mul_le_mul_of_nonneg_right hle (artin_galois_lt_lem_862 hρ core_arithmetic_eq_lem_15176).le), core_arithmetic_eq_lem_15176.2⟩

private def polynomialRingsDef_1234 {r e : ℕ} (α : Fin r → Fin (e + 1)) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)

@[simp] private theorem inj_eq_lem_278 {r e : ℕ} (α : Fin r → Fin (e + 1)) (j : Fin r) : polynomialRingsDef_1234 α j = α j := rfl

private theorem mvpoly_poly_inj_eq_lem_8 {r e : ℕ} : Function.Injective (polynomialRingsDef_1234 : (Fin r → Fin (e + 1)) → Fin r →₀ ℕ) := by
  intro α β h
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

private def mvpolyPolyDef_284 {γ σ : Type} {r : ℕ} (e : ℕ) (T : Fin r → σ) :
    MvPolynomial ((γ ⊕ (Fin r → Fin (e + 1))) ⊕ σ) ℤ :=
  ∑ α : Fin r → Fin (e + 1), X (Sum.inl (Sum.inr α)) * ∏ j, X (Sum.inr (T j)) ^ (α j : ℕ)

private theorem artin_galois_prop_lem_1376 {γ σ L : Type} [CommRing L] {r : ℕ} (e : ℕ) (T : Fin r → σ)
    (c : γ ⊕ (Fin r → Fin (e + 1)) → L) (v : σ → L) :
    aeval (Sum.elim c v) (mvpolyPolyDef_284 (γ := γ) e T) = ∑ α : Fin r → Fin (e + 1), c (Sum.inr α) * ∏ j, v (T j) ^ (α j : ℕ) := by
  simp [mvpolyPolyDef_284, map_sum, map_mul, map_prod, map_pow, aeval_X]

private theorem artin_galois_eq_lem_126 {γ γ' σ L : Type} (c : γ ⊕ γ' → L) (w : σ → L) :
    Sum.elim c w ∘ Sum.map Sum.inl id = Sum.elim (c ∘ Sum.inl) w := by
  funext x
  rcases x with j | i <;> rfl

private def IsWittSubspaceLtPred2 {L : Type} [Zero L] {r s : ℕ} (u : Fin r → L) : Fin s → L :=
  fun i => if hi : (i : ℕ) < r then u ⟨i, hi⟩ else 0

private theorem artin_galois_eq_lem_1904 {L : Type} [Zero L] {r s : ℕ} (hrs : r ≤ s) (u : Fin r → L) :
    IsWittSubspaceLtPred2 u ∘ Fin.castLE hrs = u := by
  funext j
  simp [IsWittSubspaceLtPred2, Fin.castLE]

private theorem artin_galois_not_of_sum_prod_lem {κ L : Type} [Field κ] [Field L] [Algebra κ L] {r s e : ℕ}
    (hrs : r ≤ s) (u : Fin r → L) (a : (Fin r → Fin (e + 1)) → κ) (α₀ : Fin r → Fin (e + 1)) (hα : a α₀ ≠ 0)
    (hrel : ∑ α : Fin r → Fin (e + 1), algebraMap κ L (a α) * ∏ j, u j ^ (α j : ℕ) = 0) :
    ¬ AlgebraicIndependent κ (IsWittSubspaceLtPred2 (s := s) u) := by
  intro hind
  have hQ : rename (Fin.castLE hrs) (∑ α, monomial (polynomialRingsDef_1234 α) (a α)) = 0 := by
    apply hind.eq_zero_of_aeval_eq_zero
    rw [aeval_rename, artin_galois_eq_lem_1904]
    simpa [map_sum, aeval_monomial, Finsupp.prod_fintype] using hrel
  have h_ne_zero_hyp_604 := rename_injective _ (Fin.castLE_injective hrs) (hQ.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) κ => p.coeff (polynomialRingsDef_1234 α₀)) h_ne_zero_hyp_604
  simp [MvPolynomial.coeff_monomial, mvpoly_poly_inj_eq_lem_8.eq_iff] at hcoeff
  exact hα hcoeff

private theorem ideal_prop_of_mvpoly_poly_lem_8 (exchange : WittSubspaceStruct96) {γ σ : Type} {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)}
    {h₂ : MvPolynomial (γ ⊕ σ) ℤ} {r s e : ℕ} (hrs : r ≤ s) (T : Fin r → σ)
    (halg : ∀ (L : Type) [Field L] [CharZero L] (v' : γ ⊕ σ → L), (∀ f ∈ I, aeval v' f = 0) → aeval v' h₂ ≠ 0 →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ Sum.map id T))) (v' i))
    (α₀ : Fin r → Fin (e + 1)) :
    MvpolyPolyIdealStruct56 (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {mvpolyPolyDef_284 (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) s := by
  intro L _ _ c w hon T'
  obtain ⟨hI', coeff_ne_zero_of_val_lem⟩ := hon
  have hsub : ∀ f ∈ I, aeval (Sum.elim (c ∘ Sum.inl) w) f = 0 := by
    intro f hf
    have := hI' _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
    rwa [aeval_rename, artin_galois_eq_lem_126] at this
  rw [map_mul, aeval_rename, artin_galois_eq_lem_126, aeval_X] at coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_740 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
  have hα : c (Sum.inr α₀) ≠ 0 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
  have hrel := hI' _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  rw [artin_galois_prop_lem_1376] at hrel
  have h_step_hyp_4280 := halg L (Sum.elim (c ∘ Sum.inl) w) hsub h_ne_zero_hyp_740
  have ht : ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (IsWittSubspaceLtPred2 (s := s) (w ∘ T)) :=
    artin_galois_not_of_sum_prod_lem hrs (w ∘ T)
      (fun α => ⟨c (Sum.inr α), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩) α₀
      (fun h0 => hα (by have := congrArg Subtype.val h0; exact this)) hrel
  refine exchange (IntermediateField.adjoin ℚ (Set.range c)) L s (IsWittSubspaceLtPred2 (w ∘ T)) (w ∘ T') ht fun i => ?_
  have hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim (c ∘ Sum.inl) w ∘ Sum.map id T)))
      (w (T' i)) := h_step_hyp_4280 (Sum.inr (T' i))
  refine artin_galois_prop_lem_2762 ?_ hy
  rintro _ ⟨j | j, rfl⟩
  · exact Or.inl ⟨⟨c (Sum.inl j), IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩⟩, rfl⟩
  · exact Or.inr ⟨Fin.castLE hrs j, congrFun (artin_galois_eq_lem_1904 hrs (w ∘ T)) j⟩

theorem artin_galois_eq_lem_932 : IsWittSubspaceEqPred606 := by
  intro point core_arithmetic_prop_lem_1492 exchange generic 𝒟 relation P 𝒰 ε hε s below γ _ I h hprime hdom hh h_step_hyp_26934
  classical
  obtain ⟨Φ, c, ι, T, hκ, hT, htop, hI⟩ := generic P.K γ 𝒰.WittSubspaceNs16 𝒰.gen (discr_log_abs_lt_lem 𝒰) I hprime hdom
  have hs : Φ.s ≤ s := by
    by_contra hlt
    have hle : s + 1 ≤ Φ.s := by omega
    have hon : IsMvpolyPolyPropPred186 I h c (ι ∘ 𝒰.gen) := ⟨fun f hf => (hI f).mpr hf, fun h0 => hh ((hI h).mp h0)⟩
    have hb := Φ.basis.1.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    rw [hκ, hT] at hb
    exact h_step_hyp_26934 Φ.K c (ι ∘ 𝒰.gen) hon (T ∘ Fin.castLE hle) hb
  obtain ⟨G₀, G, e, hrel⟩ := relation P 𝒰 ε hε γ Φ c ι (𝒰.gen ∘ T) hκ hT htop
  obtain ⟨h₁, hh₁, hspec⟩ := point Φ.K (γ ⊕ 𝒰.WittSubspaceNs16) (Sum.elim c (ι ∘ 𝒰.gen)) htop G
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)))
      (Sum.elim c (ι ∘ 𝒰.gen) i) := by
    intro i
    have h_step_hyp_39136 : IntermediateField.adjoin ℚ (Set.range c) ≤
        IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
    have hle : (Algebra.adjoin Φ.κ (Set.range Φ.T)).toSubring ≤
        (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T))).toSubalgebra.toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
      · have ha : (a : Φ.K) ∈ IntermediateField.adjoin ℚ (Set.range c) := by
          rw [← hκ]
          exact a.2
        exact h_step_hyp_39136 ha
      · rw [hT]
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩
    exact artin_galois_prop_lem_1058 (fun x hx => hle hx) (Φ.basis.isAlgebraic.isAlgebraic _)
  obtain ⟨h₂, hh₂, h_step_hyp_10460⟩ :=
    core_arithmetic_prop_lem_1492 Φ.K (γ ⊕ 𝒰.WittSubspaceNs16) (γ ⊕ Fin Φ.s) (Sum.elim c (ι ∘ 𝒰.gen)) (Sum.map id T) halg
  have sumDef_588 : ∀ α₀ : Fin Φ.s → Fin (e + 1), 𝒰.IsMvpolyPolyPropPred160 𝒟 ε
      (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {mvpolyPolyDef_284 (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) := fun α₀ =>
    below (γ ⊕ (Fin Φ.s → Fin (e + 1))) _ _ (ideal_prop_of_mvpoly_poly_lem_8 exchange hs T
      (fun L _ _ v' hI' coeff_ne_zero_of_val_lem => h_step_hyp_10460 L v' (fun f hf => hI' f ((hI f).mp hf)) coeff_ne_zero_of_val_lem) α₀)
  choose h_step_hyp_19476 h_step_hyp_16974 using sumDef_588
  refine ⟨h₁ * h₂, fun hmem => ?_, ?_⟩
  · have := (hI _).mpr hmem
    rw [map_mul] at this
    exact mul_ne_zero hh₁ hh₂ this
  refine ⟨G₀ ∪ Finset.univ.biUnion h_step_hyp_19476, fun d hd => ?_⟩
  choose h_step_hyp_16976 h_step_hyp_55214 h_eq_hyp_7670 using fun α₀ => h_step_hyp_16974 α₀ d hd
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin Φ.s → Fin (e + 1))).Nonempty := Finset.univ_nonempty
  have hη : 0 < Finset.univ.inf' coeff_ne_zero_of_val_lem h_step_hyp_16976 := (Finset.lt_inf'_iff coeff_ne_zero_of_val_lem).mpr fun α₀ _ => h_step_hyp_55214 α₀
  obtain ⟨ρ₁, h_le_hyp_12318, h_sum_hyp_324⟩ := hrel d hd _ hη
  have hρ : 0 < min ρ₁ (Finset.univ.inf' coeff_ne_zero_of_val_lem h_step_hyp_16976) := lt_min h_le_hyp_12318 hη
  refine ⟨_, hρ, fun F _ _ hF z₀ c' hG hc hon h_step_hyp_43232 => ?_⟩
  have nat_deg_eq_of_mvpoly_poly_lem_12 := artin_galois_lt_lem_862 hρ h_step_hyp_43232
  obtain ⟨h_step_hyp_44226, h_step_hyp_61054⟩ := hon
  rw [map_mul] at h_step_hyp_61054
  have h_eq_hyp_6080 := left_ne_zero_of_mul h_step_hyp_61054
  have h_eq_hyp_9002 := right_ne_zero_of_mul h_step_hyp_61054
  obtain ⟨z, h_step_hyp_24340, hz⟩ :=
    hspec F (Sum.elim c' fun i => z₀.val (𝒰.gen i)) (fun f hf => h_step_hyp_44226 f ((hI f).mp hf)) h_eq_hyp_6080
  have deriv_card_coeff_prop_lem : ∀ j, ht (z.val (c j)) ≤ ρ₁ * tensorLiouvilleDef_6 P z₀ := by
    intro j
    have h_step_hyp_364 : z.val (c j) = c' j := hz (Sum.inl j)
    rw [h_step_hyp_364]
    exact (hc j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) nat_deg_eq_of_mvpoly_poly_lem_12.le)
  obtain ⟨H, hH, IsPolyCoeffNatDegLePred6, hcoeff, h_step_hyp_24646⟩ := h_sum_hyp_324 F hF z₀ z (fun g hg => hG g (Finset.mem_union_left _ hg)) h_step_hyp_24340
    (fun i => hz (Sum.inr i)) deriv_card_coeff_prop_lem (artin_galois_prop_lem_690 hρ (min_le_left _ _) h_step_hyp_43232)
  have hbound : ∀ m ∈ H.support, ∀ j, m j < e + 1 := fun m hm j =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree H j).trans IsPolyCoeffNatDegLePred6))
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hH
  let α₀ : Fin Φ.s → Fin (e + 1) := fun j => ⟨m j, hbound m (mem_support_iff.mpr hm) j⟩
  have hα₀ : polynomialRingsDef_1234 α₀ = m := by
    ext j
    simp [α₀]
  have h_le_hyp_8542 : Finset.univ.inf' coeff_ne_zero_of_val_lem h_step_hyp_16976 ≤ h_step_hyp_16976 α₀ := Finset.inf'_le _ (Finset.mem_univ α₀)
  let c'' : γ ⊕ (Fin Φ.s → Fin (e + 1)) → F := Sum.elim c' fun α => H.coeff (polynomialRingsDef_1234 α)
  refine h_eq_hyp_7670 α₀ F hF z₀ c''
    (fun g hg => hG g (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨α₀, Finset.mem_univ _, hg⟩))) ?_ ⟨?_, ?_⟩
    (artin_galois_prop_lem_690 hρ ((min_le_right _ _).trans h_le_hyp_8542) h_step_hyp_43232)
  · rintro (j | α)
    · exact (hc j).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h_le_hyp_8542) nat_deg_eq_of_mvpoly_poly_lem_12.le)
    · exact (hcoeff _).trans (mul_le_mul_of_nonneg_right h_le_hyp_8542 nat_deg_eq_of_mvpoly_poly_lem_12.le)
  ·
    have h_eq_hyp_6356 : (fun i => z.val (Φ.T i)) = fun j => z₀.val (𝒰.gen (T j)) := by
      funext j
      rw [hT]
      exact hz (Sum.inr (T j))
    rw [h_eq_hyp_6356, eval_eq'] at h_step_hyp_24646
    have hsupp : H.support ⊆ Finset.univ.image (polynomialRingsDef_1234 : (Fin Φ.s → Fin (e + 1)) → Fin Φ.s →₀ ℕ) := by
      intro m hm
      refine Finset.mem_image.mpr ⟨fun j => ⟨m j, hbound m hm j⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp
    rw [Finset.sum_subset hsupp (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_image (fun a _ b _ hab => mvpoly_poly_inj_eq_lem_8 hab)] at h_step_hyp_24646
    have det_exists_lem_30 : I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {mvpolyPolyDef_284 (γ := γ) e T} ≤
        RingHom.ker (aeval (Sum.elim c'' fun i => z₀.val (𝒰.gen i))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) (Ideal.span_le.mpr ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename, artin_galois_eq_lem_126]
        exact h_step_hyp_44226 f hf
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, artin_galois_prop_lem_1376]
        simpa [c''] using h_step_hyp_24646
    exact fun f hf => det_exists_lem_30 hf
  · rw [map_mul, aeval_rename, artin_galois_eq_lem_126, aeval_X]
    refine mul_ne_zero h_eq_hyp_9002 ?_
    show H.coeff (polynomialRingsDef_1234 α₀) ≠ 0
    rw [hα₀]
    exact hm

end Arithmetic2.V.ArtinGaloisNs60
