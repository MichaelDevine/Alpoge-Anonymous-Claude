module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open NumberField Height Module aux_sym_4157 MvPolynomial

private theorem of_ring_hom_alg_hom_lem_32 {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A L]
    [Algebra B L] (f : A →+* B) (hf : Function.Injective f) (hc : ∀ a, algebraMap B L (f a) = algebraMap A L a)
    {x : L} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  have hcomp : (algebraMap B L).comp f = algebraMap A L := RingHom.ext hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpx]

private theorem aux_lem_8113 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {E₁ : IntermediateField ℚ L}
    {E₂ : IntermediateField κ L} (h : ∀ x ∈ E₁, x ∈ E₂) {y : L} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  of_ring_hom_alg_hom_lem_32
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem of_intermediate_field_subalgebra_lem_6 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S : Subalgebra κ L}
    {E : IntermediateField ℚ L} (h : ∀ x ∈ S, x ∈ E) {y : L} (hy : IsAlgebraic S y) : IsAlgebraic E y :=
  of_ring_hom_alg_hom_lem_32
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem intermediate_field_of_alg_hom_lem {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S U : Set L}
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
  exact aux_lem_8113 hsub hy

private theorem intermediate_field_eq_lem_24 {P : Pair} (𝒰 : AuxNs100 P) : IntermediateField.adjoin ℚ (Set.range 𝒰.gen) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← P.intermediate_field_fld_3, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩

private theorem log_lt_of_number_field_lem (F : Type) [Field F] [NumberField F] : 0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem lt_of_number_field_lem_9 {P : Pair} {𝒰 : AuxNs100 P} {ε ρ : ℝ} (hρ : 0 < ρ) {F : Type} [Field F]
    [NumberField F] {z : AuxStruct13 P.K F} (aux_sym_6589 : 𝒰.numberFieldDef_210 ε ρ z) : 0 < aux_sym_226 P z :=
  pos_of_mul_pos_right ((log_lt_of_number_field_lem F).trans_le aux_sym_6589.1) hρ.le

private theorem of_number_field_lem_19 {P : Pair} {𝒰 : AuxNs100 P} {ε ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') {F : Type}
    [Field F] [NumberField F] {z : AuxStruct13 P.K F} (aux_sym_6589 : 𝒰.numberFieldDef_210 ε ρ z) : 𝒰.numberFieldDef_210 ε ρ' z :=
  ⟨aux_sym_6589.1.trans (mul_le_mul_of_nonneg_right hle (lt_of_number_field_lem_9 hρ aux_sym_6589).le), aux_sym_6589.2⟩

private def aux_sym_10904 {r e : ℕ} (α : Fin r → Fin (e + 1)) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)

@[simp] private theorem aux_lem_15850 {r e : ℕ} (α : Fin r → Fin (e + 1)) (j : Fin r) : aux_sym_10904 α j = α j := rfl

private theorem aux_injective_lem_124 {r e : ℕ} : Function.Injective (aux_sym_10904 : (Fin r → Fin (e + 1)) → Fin r →₀ ℕ) := by
  intro α β h
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

private def mvpolyDef_61 {γ σ : Type} {r : ℕ} (e : ℕ) (T : Fin r → σ) :
    MvPolynomial ((γ ⊕ (Fin r → Fin (e + 1))) ⊕ σ) ℤ :=
  ∑ α : Fin r → Fin (e + 1), X (Sum.inl (Sum.inr α)) * ∏ j, X (Sum.inr (T j)) ^ (α j : ℕ)

private theorem aeval_sum_eq_lem_6 {γ σ L : Type} [CommRing L] {r : ℕ} (e : ℕ) (T : Fin r → σ)
    (c : γ ⊕ (Fin r → Fin (e + 1)) → L) (v : σ → L) :
    aeval (Sum.elim c v) (mvpolyDef_61 (γ := γ) e T) = ∑ α : Fin r → Fin (e + 1), c (Sum.inr α) * ∏ j, v (T j) ^ (α j : ℕ) := by
  simp [mvpolyDef_61, map_sum, map_mul, map_prod, map_pow, aeval_X]

private theorem aux_eq_lem_268 {γ γ' σ L : Type} (c : γ ⊕ γ' → L) (w : σ → L) :
    Sum.elim c w ∘ Sum.map Sum.inl id = Sum.elim (c ∘ Sum.inl) w := by
  funext x
  rcases x with j | i <;> rfl

private def aux_sym_287 {L : Type} [Zero L] {r s : ℕ} (u : Fin r → L) : Fin s → L :=
  fun i => if hi : (i : ℕ) < r then u ⟨i, hi⟩ else 0

private theorem aux_eq_lem_3188 {L : Type} [Zero L] {r s : ℕ} (hrs : r ≤ s) (u : Fin r → L) :
    aux_sym_287 u ∘ Fin.castLE hrs = u := by
  funext j
  simp [aux_sym_287, Fin.castLE]

private theorem of_alg_hom_sum_lem {κ L : Type} [Field κ] [Field L] [Algebra κ L] {r s e : ℕ}
    (hrs : r ≤ s) (u : Fin r → L) (a : (Fin r → Fin (e + 1)) → κ) (α₀ : Fin r → Fin (e + 1)) (hα : a α₀ ≠ 0)
    (hrel : ∑ α : Fin r → Fin (e + 1), algebraMap κ L (a α) * ∏ j, u j ^ (α j : ℕ) = 0) :
    ¬ AlgebraicIndependent κ (aux_sym_287 (s := s) u) := by
  intro hind
  have hQ : rename (Fin.castLE hrs) (∑ α, monomial (aux_sym_10904 α) (a α)) = 0 := by
    apply hind.eq_zero_of_aeval_eq_zero
    rw [aeval_rename, aux_eq_lem_3188]
    simpa [map_sum, aeval_monomial, Finsupp.prod_fintype] using hrel
  have h_step_17208 := rename_injective _ (Fin.castLE_injective hrs) (hQ.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) κ => p.coeff (aux_sym_10904 α₀)) h_step_17208
  simp [MvPolynomial.coeff_monomial, aux_injective_lem_124.eq_iff] at hcoeff
  exact hα hcoeff

private theorem ideal_of_intermediate_field_mvpoly_lem (exchange : intermediateFieldDef_19) {γ σ : Type} {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)}
    {h₂ : MvPolynomial (γ ⊕ σ) ℤ} {r s e : ℕ} (hrs : r ≤ s) (T : Fin r → σ)
    (halg : ∀ (L : Type) [Field L] [CharZero L] (v' : γ ⊕ σ → L), (∀ f ∈ I, aeval v' f = 0) → aeval v' h₂ ≠ 0 →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ Sum.map id T))) (v' i))
    (α₀ : Fin r → Fin (e + 1)) :
    intermediateFieldMvpolyIdealDef_5 (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {mvpolyDef_61 (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) s := by
  intro L _ _ c w hon T'
  obtain ⟨hI', aux_sym_8036⟩ := hon
  have hsub : ∀ f ∈ I, aeval (Sum.elim (c ∘ Sum.inl) w) f = 0 := by
    intro f hf
    have := hI' _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
    rwa [aeval_rename, aux_eq_lem_268] at this
  rw [map_mul, aeval_rename, aux_eq_lem_268, aeval_X] at aux_sym_8036
  have h_step_21213 := left_ne_zero_of_mul aux_sym_8036
  have hα : c (Sum.inr α₀) ≠ 0 := right_ne_zero_of_mul aux_sym_8036
  have hrel := hI' _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  rw [aeval_sum_eq_lem_6] at hrel
  have h_step_3772 := halg L (Sum.elim (c ∘ Sum.inl) w) hsub h_step_21213
  have ht : ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (aux_sym_287 (s := s) (w ∘ T)) :=
    of_alg_hom_sum_lem hrs (w ∘ T)
      (fun α => ⟨c (Sum.inr α), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩) α₀
      (fun h0 => hα (by have := congrArg Subtype.val h0; exact this)) hrel
  refine exchange (IntermediateField.adjoin ℚ (Set.range c)) L s (aux_sym_287 (w ∘ T)) (w ∘ T') ht fun i => ?_
  have hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim (c ∘ Sum.inl) w ∘ Sum.map id T)))
      (w (T' i)) := h_step_3772 (Sum.inr (T' i))
  refine intermediate_field_of_alg_hom_lem ?_ hy
  rintro _ ⟨j | j, rfl⟩
  · exact Or.inl ⟨⟨c (Sum.inl j), IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩⟩, rfl⟩
  · exact Or.inr ⟨Fin.castLE hrs j, congrFun (aux_eq_lem_3188 hrs (w ∘ T)) j⟩

theorem aux_lem_3122 : auxDef_5092 := by
  intro point aux_sym_4310 exchange aux_sym_7162 𝒟 relation P 𝒰 ε hε s below γ _ I h hprime hdom hh h_step_23817
  classical
  obtain ⟨Φ, c, ι, T, hκ, hT, htop, hI⟩ := aux_sym_7162 P.K γ 𝒰.AuxNs73 𝒰.gen (intermediate_field_eq_lem_24 𝒰) I hprime hdom
  have hs : Φ.s ≤ s := by
    by_contra hlt
    have hle : s + 1 ≤ Φ.s := by omega
    have hon : mvpolyIdealAevalDef_14 I h c (ι ∘ 𝒰.gen) := ⟨fun f hf => (hI f).mpr hf, fun h0 => hh ((hI h).mp h0)⟩
    have hb := Φ.basis.1.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    rw [hκ, hT] at hb
    exact h_step_23817 Φ.K c (ι ∘ 𝒰.gen) hon (T ∘ Fin.castLE hle) hb
  obtain ⟨G₀, G, e, hrel⟩ := relation P 𝒰 ε hε γ Φ c ι (𝒰.gen ∘ T) hκ hT htop
  obtain ⟨h₁, hh₁, hspec⟩ := point Φ.K (γ ⊕ 𝒰.AuxNs73) (Sum.elim c (ι ∘ 𝒰.gen)) htop G
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)))
      (Sum.elim c (ι ∘ 𝒰.gen) i) := by
    intro i
    have h_step_34580 : IntermediateField.adjoin ℚ (Set.range c) ≤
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
        exact h_step_34580 ha
      · rw [hT]
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩
    exact of_intermediate_field_subalgebra_lem_6 (fun x hx => hle hx) (Φ.basis.isAlgebraic.isAlgebraic _)
  obtain ⟨h₂, hh₂, h_step_9195⟩ :=
    aux_sym_4310 Φ.K (γ ⊕ 𝒰.AuxNs73) (γ ⊕ Fin Φ.s) (Sum.elim c (ι ∘ 𝒰.gen)) (Sum.map id T) halg
  have aux_sym_9871 : ∀ α₀ : Fin Φ.s → Fin (e + 1), 𝒰.numberFieldMvpolyIdealDef_10 𝒟 ε
      (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {mvpolyDef_61 (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) := fun α₀ =>
    below (γ ⊕ (Fin Φ.s → Fin (e + 1))) _ _ (ideal_of_intermediate_field_mvpoly_lem exchange hs T
      (fun L _ _ v' hI' aux_sym_8036 => h_step_9195 L v' (fun f hf => hI' f ((hI f).mp hf)) aux_sym_8036) α₀)
  choose h_step_17233 h_step_14961 using aux_sym_9871
  refine ⟨h₁ * h₂, fun hmem => ?_, ?_⟩
  · have := (hI _).mpr hmem
    rw [map_mul] at this
    exact mul_ne_zero hh₁ hh₂ this
  refine ⟨G₀ ∪ Finset.univ.biUnion h_step_17233, fun d hd => ?_⟩
  choose h_step_14962 h_step_48886 h_step_43943 using fun α₀ => h_step_14961 α₀ d hd
  have aux_sym_8036 : (Finset.univ : Finset (Fin Φ.s → Fin (e + 1))).Nonempty := Finset.univ_nonempty
  have hη : 0 < Finset.univ.inf' aux_sym_8036 h_step_14962 := (Finset.lt_inf'_iff aux_sym_8036).mpr fun α₀ _ => h_step_48886 α₀
  obtain ⟨ρ₁, h_step_44265, h_step_49645⟩ := hrel d hd _ hη
  have hρ : 0 < min ρ₁ (Finset.univ.inf' aux_sym_8036 h_step_14962) := lt_min h_step_44265 hη
  refine ⟨_, hρ, fun F _ _ hF z₀ c' hG hc hon h_step_38176 => ?_⟩
  have aux_sym_3318 := lt_of_number_field_lem_9 hρ h_step_38176
  obtain ⟨h_step_39067, h_step_54027⟩ := hon
  rw [map_mul] at h_step_54027
  have h_step_34968 := left_ne_zero_of_mul h_step_54027
  have h_step_51539 := right_ne_zero_of_mul h_step_54027
  obtain ⟨z, h_step_21571, hz⟩ :=
    hspec F (Sum.elim c' fun i => z₀.val (𝒰.gen i)) (fun f hf => h_step_39067 f ((hI f).mp hf)) h_step_34968
  have aux_sym_1439 : ∀ j, ht (z.val (c j)) ≤ ρ₁ * aux_sym_226 P z₀ := by
    intro j
    have h_step_281 : z.val (c j) = c' j := hz (Sum.inl j)
    rw [h_step_281]
    exact (hc j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) aux_sym_3318.le)
  obtain ⟨H, hH, aux_sym_8921, hcoeff, h_step_21811⟩ := h_step_49645 F hF z₀ z (fun g hg => hG g (Finset.mem_union_left _ hg)) h_step_21571
    (fun i => hz (Sum.inr i)) aux_sym_1439 (of_number_field_lem_19 hρ (min_le_left _ _) h_step_38176)
  have hbound : ∀ m ∈ H.support, ∀ j, m j < e + 1 := fun m hm j =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree H j).trans aux_sym_8921))
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hH
  let α₀ : Fin Φ.s → Fin (e + 1) := fun j => ⟨m j, hbound m (mem_support_iff.mpr hm) j⟩
  have hα₀ : aux_sym_10904 α₀ = m := by
    ext j
    simp [α₀]
  have h_step_30649 : Finset.univ.inf' aux_sym_8036 h_step_14962 ≤ h_step_14962 α₀ := Finset.inf'_le _ (Finset.mem_univ α₀)
  let c'' : γ ⊕ (Fin Φ.s → Fin (e + 1)) → F := Sum.elim c' fun α => H.coeff (aux_sym_10904 α)
  refine h_step_43943 α₀ F hF z₀ c''
    (fun g hg => hG g (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨α₀, Finset.mem_univ _, hg⟩))) ?_ ⟨?_, ?_⟩
    (of_number_field_lem_19 hρ ((min_le_right _ _).trans h_step_30649) h_step_38176)
  · rintro (j | α)
    · exact (hc j).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h_step_30649) aux_sym_3318.le)
    · exact (hcoeff _).trans (mul_le_mul_of_nonneg_right h_step_30649 aux_sym_3318.le)
  ·
    have h_step_36618 : (fun i => z.val (Φ.T i)) = fun j => z₀.val (𝒰.gen (T j)) := by
      funext j
      rw [hT]
      exact hz (Sum.inr (T j))
    rw [h_step_36618, eval_eq'] at h_step_21811
    have hsupp : H.support ⊆ Finset.univ.image (aux_sym_10904 : (Fin Φ.s → Fin (e + 1)) → Fin Φ.s →₀ ℕ) := by
      intro m hm
      refine Finset.mem_image.mpr ⟨fun j => ⟨m j, hbound m hm j⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp
    rw [Finset.sum_subset hsupp (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_image (fun a _ b _ hab => aux_injective_lem_124 hab)] at h_step_21811
    have aux_sym_5181 : I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {mvpolyDef_61 (γ := γ) e T} ≤
        RingHom.ker (aeval (Sum.elim c'' fun i => z₀.val (𝒰.gen i))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) (Ideal.span_le.mpr ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename, aux_eq_lem_268]
        exact h_step_39067 f hf
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, aeval_sum_eq_lem_6]
        simpa [c''] using h_step_21811
    exact fun f hf => aux_sym_5181 hf
  · rw [map_mul, aeval_rename, aux_eq_lem_268, aeval_X]
    refine mul_ne_zero h_step_51539 ?_
    show H.coeff (aux_sym_10904 α₀) ≠ 0
    rw [hα₀]
    exact hm

end aux_sym_5167.V.AuxNs296
