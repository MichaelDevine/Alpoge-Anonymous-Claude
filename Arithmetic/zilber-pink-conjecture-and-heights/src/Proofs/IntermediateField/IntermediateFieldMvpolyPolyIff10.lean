import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5369
open aux_sym_9078.aux_sym_3096 MvPolynomial Filter Topology

theorem alg_hom_iff_of_intermediate_field_ring_hom_lem {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {j : R →+* L} {π : R} (hF : aux_sym_3096.aux_sym_907 K j)
    (hπ : Prime π) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {O O' : ValuationSubring L} (aux_sym_2706 : IntermediateField K L)
    [FiniteDimensional K aux_sym_2706] (hO : aux_sym_3096.Over j π O) (h_step_27837 : aux_sym_3096.Over j π O') :
    ∃ ι : aux_sym_2706 →ₐ[K] L, ∀ a : aux_sym_2706, (a : L) ∈ O' ↔ ι a ∈ O := by
  classical
  obtain ⟨q, hq⟩ := hF.mem π
  have d := hO.aux_sym_8326 hF hπ hn hq
  have d' := h_step_27837.aux_sym_8326 hF hπ hn hq
  by_contra hn
  have : ∀ ι : aux_sym_2706 →ₐ[K] L, ∃ s : aux_sym_2706, (∀ σ : aux_sym_2706 →ₐ[K] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : aux_sym_2706, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : aux_sym_2706, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.aux_sym_254 ι).le_of_valuation_lem_219 (d'.aux_sym_254 aux_sym_2706.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := alg_hom_le_lem_43 (K := K) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact le_of_valuation_lem_427 _ m)
    have e : (((a - m)⁻¹ : aux_sym_2706) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (le_of_valuation_lem_427 _ m))
  choose s s1 s2 aux_sym_7098 using this
  let x : aux_sym_2706 := ∏ i, s i
  set N := (minpoly K (x : L)).natDegree
  have h1 : (x : L) ^ N / algebraMap K L q ∈ O' := mem_of_alg_hom_coeff_lem (K := K) O' fun i =>
    hO.aux_sym_1626 hF hπ h_step_27837 (aux_lem_381 O.toSubring (fun g => by
      have l : O.valuation (aux_sym_3096.aux_sym_4713 aux_sym_2706 g x) < 1 := by
        simp only [x, map_prod]; exact prod_lt_of_finset_lem (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have aux_sym_1247 := d.aux_sym_32 (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, g.commutes, map_div₀, map_pow]
      exact div_le_one_of_le₀ aux_sym_1247 zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => aux_sym_7098 i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ d'.aux_sym_233] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem eq_of_mvpoly_lem_53 {R : Type} [CommRing R] {n : ℕ} (x : MvPolynomial (Fin (n + 1)) R) :
    ∃ q r, x = X 0 * q + rename Fin.succ r := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨q, r, rfl⟩ := hp
    obtain ⟨q', r', rfl⟩ := hp'
    exact ⟨q + q', r + r', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨q, r, rfl⟩ := hp
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨X 0 * q + rename Fin.succ r, 0, by rw [map_zero]; ring⟩
    · exact ⟨q * X i.succ, r * X i, by rw [map_mul, rename_X]; ring⟩
theorem aux_lem_5863 {R : Type} [CommRing R] {n : ℕ} {c : MvPolynomial (Fin n) R}
    (h : (X 0 : MvPolynomial (Fin (n + 1)) R) ∣ rename Fin.succ c) : c = 0 := by
  have := map_dvd (aeval (R := R) (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R)) h
  rw [aeval_rename] at this
  simpa [Function.comp_def] using this

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L}
abbrev aux_sym_2730 (L : Type) [Field L] [CharZero L] := algebraicClosure ℚ L
def aux_sym_7167 (T : Fin (n + 1) → L) : MvPolynomial (Fin (n + 1)) (aux_sym_2730 L) →+* L :=
  (aeval T : MvPolynomial (Fin (n + 1)) (aux_sym_2730 L) →ₐ[aux_sym_2730 L] L).toRingHom
abbrev AuxNs249 (T : Fin (n + 1) → L) : IntermediateField (aux_sym_2730 L) L := IntermediateField.adjoin (aux_sym_2730 L) (Set.range T)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem aux_lem_12527 (hT : AlgebraicIndependent ℚ T) {O : ValuationSubring L} (h : aux_sym_3096.Over (aux_sym_1037 T) (X 0) O) :
    aux_sym_3096.Over (aux_sym_7167 T) (X 0) O := by
  have hq : ∀ q : ℚ, (q : L) ∈ O := fun q =>
    aux_lem_21016 ((of_mvpoly_lem_37 hT h).nat q.den q.den_ne_zero) (by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]; exact intCast_mem _ _)
  have hk : ∀ a : aux_sym_2730 L, (a : L) ∈ O := fun a => by
    obtain ⟨p, hp, e⟩ := (mem_algebraicClosure_iff.1 a.2).isIntegral
    exact mem_of_poly_coeff_lem_7 O (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact hq _)
      (by rwa [Polynomial.eval_map])
  have aux_sym_5939 : ∀ i, aux_sym_7167 T (X i) = T i := fun i => by simp [aux_sym_7167]
  have hm : ∀ x, aux_sym_7167 T x ∈ O := fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => simpa [aux_sym_7167] using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aux_sym_5939]; exact mul_mem hp (by simpa using (h (X i)).1)
  have h0 : ∀ q, O.valuation (aux_sym_7167 T (X 0 * q)) < 1 := fun q => by
    have : O.valuation (T 0) < 1 := by simpa using (h (X 0)).2.2 dvd_rfl
    rw [map_mul, map_mul, aux_sym_5939]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm q))).trans_lt this
  refine fun x => ⟨hm x, fun l => ?_, by rintro ⟨q, rfl⟩; exact h0 q⟩
  obtain ⟨q, r, rfl⟩ := eq_of_mvpoly_lem_53 x
  have l' : O.valuation (aux_sym_7167 T (rename Fin.succ r)) < 1 := by
    have := O.valuation.map_sub_lt l (h0 q)
    rwa [map_add, add_sub_cancel_left] at this
  suffices r = 0 by simp [this]
  by_contra hr
  let ψ : MvPolynomial (Fin n) (aux_sym_2730 L) →+* O :=
    ((aux_sym_7167 T).comp (rename Fin.succ).toRingHom).codRestrict O fun _ => hm _
  have : Algebra.IsAlgebraic ℤ (aux_sym_2730 L) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have := Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial (Fin n) ℤ)
    (I := (IsLocalRing.maximalIdeal O).comap ψ) hr ((O.valuation_lt_one_iff _).2 l') (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine c0 (aux_lem_5863 ((h _).2.1 ?_))
  have e : aux_sym_7167 T (rename Fin.succ (MvPolynomial.map (algebraMap ℤ (aux_sym_2730 L)) c)) = aux_sym_1037 T (rename Fin.succ c) := by
    rw [← map_rename]; exact aeval_map_algebraMap (aux_sym_2730 L) T _
  rw [← e]
  exact (O.valuation_lt_one_iff _).1 hc

theorem aux_lem_33100 (hT : AlgebraicIndependent ℚ T) : aux_sym_3096.aux_sym_907 (AuxNs249 T) (aux_sym_7167 T) := by
  have hj : Function.Injective (aux_sym_7167 T) := hT.algebraicClosure
  refine ⟨hj, fun x => ⟨⟨aux_sym_7167 T x, (IntermediateField.mem_adjoin_range_iff _ _ _).2
    ⟨x, 1, by rw [map_one, div_one]; rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    change (b : L) * _ = _
    simp [e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * aeval T y = aeval T x
    rw [e]
    exact div_mul_cancel₀ _ fun e' => hy (hj (Eq.trans e' (map_zero (aux_sym_7167 T)).symm))
theorem aux_lem_2681 {b : L} (h : b ∈ AuxNs187 T) : b ∈ AuxNs249 T :=
  (IntermediateField.adjoin_le_iff (T := (AuxNs249 T).toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (fun _ hx => IntermediateField.subset_adjoin (aux_sym_2730 L) (Set.range T) hx) h
theorem aux_lem_26837 (σ : L ≃ₐ[AuxNs187 T] L) {a : L} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) :=
  h.algHom (σ.restrictScalars ℚ).toAlgHom
theorem of_alg_hom_lem_118 {O : ValuationSubring L} (h : aux_sym_3096.Over (aux_sym_1037 T) (X 0) O) (σ : L ≃ₐ[AuxNs187 T] L) :
    aux_sym_3096.Over (aux_sym_1037 T) (X 0) (aux_sym_68 O σ) := fun x => by
  have e : σ (aux_sym_1037 T x) = aux_sym_1037 T x := σ.commutes ⟨_, aux_sym_8037 _ (aux_sym_2301 T) x⟩
  have m : ∀ y, y ∈ aux_sym_68 O σ ↔ σ y ∈ O := fun _ => Iff.rfl
  refine ⟨(m _).2 (e.symm ▸ (h x).1), Iff.trans ?_ (h x).2⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, m, map_inv₀, e]

theorem aux_sym_110 [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (E : IntermediateField (AuxNs187 T) L)
    [FiniteDimensional (AuxNs187 T) E] {O : ValuationSubring L} (hO : aux_sym_3096.Over (aux_sym_1037 T) (X 0) O) (σ : L ≃ₐ[AuxNs187 T] L) :
    ∃ d : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → d a = σ a) ∧ ∀ (ι : E →ₐ[AuxNs187 T] L) a, d (ι a) ∈ O ↔ ι a ∈ O := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (AuxNs249 T) L := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsIntegral.isIntegral (R := AuxNs187 T) x)
    let f : AuxNs187 T →+* AuxNs249 T := (algebraMap (AuxNs187 T) L).codRestrict (AuxNs249 T) fun b => aux_lem_2681 b.2
    exact IsIntegral.isAlgebraic ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  let b := Module.finBasis (AuxNs187 T) E
  let S : Set L := Set.range fun p : (E →ₐ[AuxNs187 T] L) × Fin (Module.finrank (AuxNs187 T) E) => p.1 (b p.2)
  have : FiniteDimensional (AuxNs249 T) (IntermediateField.adjoin (AuxNs249 T) S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have mem : ∀ (ι : E →ₐ[AuxNs187 T] L) a, ι a ∈ IntermediateField.adjoin (AuxNs249 T) S := fun ι a => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ι.commutes]
    exact mul_mem ((IntermediateField.adjoin (AuxNs249 T) S).algebraMap_mem ⟨_, aux_lem_2681 (b.repr a i).2⟩)
      (IntermediateField.subset_adjoin _ _ ⟨(ι, i), rfl⟩)
  obtain ⟨ι₁, h₁⟩ := alg_hom_iff_of_intermediate_field_ring_hom_lem (aux_lem_33100 hT.1) X_prime (fun m hm d => by
    have := map_dvd constantCoeff d
    simp at this; exact hm this) (IntermediateField.adjoin (AuxNs249 T) S) (aux_lem_12527 hT.1 (of_alg_hom_lem_118 hO σ)) (aux_lem_12527 hT.1 hO)
  obtain ⟨g₀, hg⟩ := alg_hom_eq_of_intermediate_field_lem_6 _ ι₁
  let σ₀ : L ≃ₐ[AuxNs187 T] L := AlgEquiv.ofRingEquiv (f := g₀.toRingEquiv) fun x => g₀.commutes ⟨x, aux_lem_2681 x.2⟩
  refine ⟨σ₀.trans σ, fun a ha => congrArg σ (g₀.commutes
    ⟨a, (AuxNs249 T).algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩), fun ι a => ?_⟩
  have := h₁ ⟨_, mem ι a⟩
  rw [← hg] at this
  exact this.symm

theorem aux_sym_4111 : mvpolyCardDef_18 := by
  intro n L _ _ _ T hT E _ O I₀ hO hI
  classical
  have := hT.isAlgebraic_field
  let r : (E →ₐ[AuxNs187 T] L) → (E →ₐ[AuxNs187 T] L) → Prop := fun ι ι' => ∃ σ σ' : L ≃ₐ[AuxNs187 T] L,
    (∀ a, IsAlgebraic ℚ a → σ a = σ' a) ∧ ι = aux_sym_81 E σ ∧ ι' = aux_sym_81 E σ'
  have aux_sym_4960 : ∀ ι ι', r ι ι' → r ι' ι := fun _ _ ⟨σ, σ', a, b, c⟩ => ⟨σ', σ, fun x h => (a x h).symm, c, b⟩
  have orbit : ∀ ι, r ι ι ∧ ∃ f : (E →ₐ[AuxNs187 T] L) → (E →ₐ[AuxNs187 T] L), Function.Injective f ∧
      (∀ ι₀ a, f ι₀ a ∈ O ↔ ι₀ a ∈ O) ∧ ∀ ι', r ι ι' ↔ ∃ ι₀ ∈ I₀, f ι₀ = ι' := fun ι => by
    obtain ⟨σ₁, h₁⟩ := alg_hom_eq_of_intermediate_field_lem_6 E ι
    have e₁ : ι = aux_sym_81 E σ₁ := AlgHom.ext fun a => (h₁ a).symm
    obtain ⟨d, aux_sym_572, h_step_41795⟩ := aux_sym_110 hT E hO σ₁
    refine ⟨⟨σ₁, σ₁, fun _ _ => rfl, e₁, e₁⟩, fun ι₀ => d.toAlgHom.comp ι₀,
      fun a b h => AlgHom.ext fun x => d.injective (AlgHom.congr_fun h x), h_step_41795, fun ι' => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, σ', h, e, rfl⟩
      refine ⟨_, (hI _).2 ⟨((σ₁.trans σ.symm).trans σ').trans d.symm, fun a ha => ?_, rfl⟩, AlgHom.ext fun a => ?_⟩
      · change d.symm (σ' (σ.symm (σ₁ a))) = a
        rw [← h _ (aux_lem_26837 _ (aux_lem_26837 _ ha)), σ.apply_symm_apply, ← aux_sym_572 a ha, d.symm_apply_apply]
      · change d (d.symm (σ' (σ.symm (σ₁ a)))) = σ' a
        have : ι a = σ a := AlgHom.congr_fun e a
        rw [d.apply_symm_apply, h₁, this, σ.symm_apply_apply]
    · rintro ⟨ι₀, h₀, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := (hI _).1 h₀
      exact ⟨σ₁, τ.trans d, fun a ha => by rw [AlgEquiv.trans_apply, hτ a ha, aux_sym_572 a ha], e₁, rfl⟩
  refine ⟨fun ι => ?_, fun B hB => ?_⟩
  · obtain ⟨h, f, -, aux_sym_2492, hf⟩ := orbit ι
    obtain ⟨ι₀, h₀, rfl⟩ := (hf ι).1 h
    exact ⟨ι₀, h₀, aux_sym_2492 ι₀⟩
  · rw [← AlgHom.card (AuxNs187 T) E L, mul_comm _ (Fintype.card _), ← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul r (fun ι _ => ?_) fun ι _ => ?_
    · obtain ⟨-, f, aux_sym_4494, -, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective I₀ aux_sym_4494]
      congr 1; ext ι'; simp [hf]
    · obtain ⟨-, f, aux_sym_4494, aux_sym_2492, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective (B ∩ I₀) aux_sym_4494]
      congr 1; ext ι'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨ι₀, h₀, rfl⟩ := (hf ι').1 (aux_sym_4960 _ _ h')
        exact ⟨ι₀, ⟨hB _ h _ (aux_sym_2492 ι₀), h₀⟩, rfl⟩
      · rintro ⟨ι₀, ⟨h, h₀⟩, rfl⟩
        exact ⟨hB _ h _ fun a => (aux_sym_2492 ι₀ a).symm, aux_sym_4960 _ _ ((hf _).2 ⟨ι₀, h₀, rfl⟩)⟩

end aux_sym_9078.aux_sym_6091.aux_sym_5369
