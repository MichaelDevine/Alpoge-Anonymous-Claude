import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.PolynomialRings.CurveReductionOpPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
open MatrixLinearNs2372.CurveReduction MvPolynomial Filter Topology

theorem polynomial_rings_iff_of_prime_lem_2 {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {j : R →+* L} {π : R} (hF : CurveReduction.ArtinGaloisClosureNs K j)
    (hπ : Prime π) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {O O' : ValuationSubring L} (MatrixLinearNs770 : IntermediateField K L)
    [FiniteDimensional K MatrixLinearNs770] (hO : CurveReduction.Over j π O) (h_eq_hyp_4800 : CurveReduction.Over j π O') :
    ∃ ι : MatrixLinearNs770 →ₐ[K] L, ∀ a : MatrixLinearNs770, (a : L) ∈ O' ↔ ι a ∈ O := by
  classical
  obtain ⟨q, hq⟩ := hF.mem π
  have d := hO.matrix_linear_eq_lem_10600 hF hπ hn hq
  have d' := h_eq_hyp_4800.matrix_linear_eq_lem_10600 hF hπ hn hq
  by_contra hn
  have : ∀ ι : MatrixLinearNs770 →ₐ[K] L, ∃ s : MatrixLinearNs770, (∀ σ : MatrixLinearNs770 →ₐ[K] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : MatrixLinearNs770, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : MatrixLinearNs770, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.tensorLiouvilleDef_10 ι).artin_galois_le_lem_1876 (d'.tensorLiouvilleDef_10 MatrixLinearNs770.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := artin_galois_le_lem_3496 (K := K) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact artin_galois_ne_zero_lem_780 _ m)
    have e : (((a - m)⁻¹ : MatrixLinearNs770) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (artin_galois_ne_zero_lem_780 _ m))
  choose s s1 s2 witt_subspace_eq_lem_2272 using this
  let x : MatrixLinearNs770 := ∏ i, s i
  set N := (minpoly K (x : L)).natDegree
  have h1 : (x : L) ^ N / algebraMap K L q ∈ O' := prime_coeff_exists_lem (K := K) O' fun i =>
    hO.statement_type_bridge hF hπ h_eq_hyp_4800 (witt_subspace_mem_of_submodule_lem O.toSubring (fun g => by
      have l : O.valuation (CurveReduction.matrixLinearDef_666 MatrixLinearNs770 g x) < 1 := by
        simp only [x, map_prod]; exact prod_lt_lem (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have sqrtNormIntegralDef := d.artin_galois_le_of_nat_deg_lem (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, g.commutes, map_div₀, map_pow]
      exact div_le_one_of_le₀ sqrtNormIntegralDef zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => witt_subspace_eq_lem_2272 i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ d'.nat_deg_exists_lem_2] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem polynomial_rings_exists_of_mvpoly_poly_lem_18 {R : Type} [CommRing R] {n : ℕ} (x : MvPolynomial (Fin (n + 1)) R) :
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
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 {R : Type} [CommRing R] {n : ℕ} {c : MvPolynomial (Fin n) R}
    (h : (X 0 : MvPolynomial (Fin (n + 1)) R) ∣ rename Fin.succ c) : c = 0 := by
  have := map_dvd (aeval (R := R) (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R)) h
  rw [aeval_rename] at this
  simpa [Function.comp_def] using this

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L}
abbrev IsCoreArithmeticLePred110 (L : Type) [Field L] [CharZero L] := algebraicClosure ℚ L
def mvpolyPolyDef_950 (T : Fin (n + 1) → L) : MvPolynomial (Fin (n + 1)) (IsCoreArithmeticLePred110 L) →+* L :=
  (aeval T : MvPolynomial (Fin (n + 1)) (IsCoreArithmeticLePred110 L) →ₐ[IsCoreArithmeticLePred110 L] L).toRingHom
abbrev CoreArithmeticNs124 (T : Fin (n + 1) → L) : IntermediateField (IsCoreArithmeticLePred110 L) L := IntermediateField.adjoin (IsCoreArithmeticLePred110 L) (Set.range T)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem polynomial_rings_prop_lem_790 (hT : AlgebraicIndependent ℚ T) {O : ValuationSubring L} (h : CurveReduction.Over (mvpolyPolyDef_146 T) (X 0) O) :
    CurveReduction.Over (mvpolyPolyDef_950 T) (X 0) O := by
  have hq : ∀ q : ℚ, (q : L) ∈ O := fun q =>
    val_ne_zero_lem_78 ((val_prop_of_mvpoly_poly_lem hT h).nat q.den q.den_ne_zero) (by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]; exact intCast_mem _ _)
  have hk : ∀ a : IsCoreArithmeticLePred110 L, (a : L) ∈ O := fun a => by
    obtain ⟨p, hp, e⟩ := (mem_algebraicClosure_iff.1 a.2).isIntegral
    exact artin_galois_mem_of_poly_coeff_lem_8 O (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact hq _)
      (by rwa [Polynomial.eval_map])
  have polynomialRingsDef_660 : ∀ i, mvpolyPolyDef_950 T (X i) = T i := fun i => by simp [mvpolyPolyDef_950]
  have hm : ∀ x, mvpolyPolyDef_950 T x ∈ O := fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => simpa [mvpolyPolyDef_950] using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, polynomialRingsDef_660]; exact mul_mem hp (by simpa using (h (X i)).1)
  have h0 : ∀ q, O.valuation (mvpolyPolyDef_950 T (X 0 * q)) < 1 := fun q => by
    have : O.valuation (T 0) < 1 := by simpa using (h (X 0)).2.2 dvd_rfl
    rw [map_mul, map_mul, polynomialRingsDef_660]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm q))).trans_lt this
  refine fun x => ⟨hm x, fun l => ?_, by rintro ⟨q, rfl⟩; exact h0 q⟩
  obtain ⟨q, r, rfl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_18 x
  have l' : O.valuation (mvpolyPolyDef_950 T (rename Fin.succ r)) < 1 := by
    have := O.valuation.map_sub_lt l (h0 q)
    rwa [map_add, add_sub_cancel_left] at this
  suffices r = 0 by simp [this]
  by_contra hr
  let ψ : MvPolynomial (Fin n) (IsCoreArithmeticLePred110 L) →+* O :=
    ((mvpolyPolyDef_950 T).comp (rename Fin.succ).toRingHom).codRestrict O fun _ => hm _
  have : Algebra.IsAlgebraic ℤ (IsCoreArithmeticLePred110 L) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have := Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial (Fin n) ℤ)
    (I := (IsLocalRing.maximalIdeal O).comap ψ) hr ((O.valuation_lt_one_iff _).2 l') (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine c0 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 ((h _).2.1 ?_))
  have e : mvpolyPolyDef_950 T (rename Fin.succ (MvPolynomial.map (algebraMap ℤ (IsCoreArithmeticLePred110 L)) c)) = mvpolyPolyDef_146 T (rename Fin.succ c) := by
    rw [← map_rename]; exact aeval_map_algebraMap (IsCoreArithmeticLePred110 L) T _
  rw [← e]
  exact (O.valuation_lt_one_iff _).1 hc

theorem inj_eq_lem_576 (hT : AlgebraicIndependent ℚ T) : CurveReduction.ArtinGaloisClosureNs (CoreArithmeticNs124 T) (mvpolyPolyDef_950 T) := by
  have hj : Function.Injective (mvpolyPolyDef_950 T) := hT.algebraicClosure
  refine ⟨hj, fun x => ⟨⟨mvpolyPolyDef_950 T x, (IntermediateField.mem_adjoin_range_iff _ _ _).2
    ⟨x, 1, by rw [map_one, div_one]; rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    change (b : L) * _ = _
    simp [e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * aeval T y = aeval T x
    rw [e]
    exact div_mul_cancel₀ _ fun e' => hy (hj (Eq.trans e' (map_zero (mvpolyPolyDef_950 T)).symm))
theorem polynomial_rings_mem_lem_56 {b : L} (h : b ∈ CoreArithmeticNs98 T) : b ∈ CoreArithmeticNs124 T :=
  (IntermediateField.adjoin_le_iff (T := (CoreArithmeticNs124 T).toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (fun _ hx => IntermediateField.subset_adjoin (IsCoreArithmeticLePred110 L) (Set.range T) hx) h
theorem polynomial_rings_eq_lem_6006 (σ : L ≃ₐ[CoreArithmeticNs98 T] L) {a : L} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) :=
  h.algHom (σ.restrictScalars ℚ).toAlgHom
theorem polynomial_rings_prop_lem_1022 {O : ValuationSubring L} (h : CurveReduction.Over (mvpolyPolyDef_146 T) (X 0) O) (σ : L ≃ₐ[CoreArithmeticNs98 T] L) :
    CurveReduction.Over (mvpolyPolyDef_146 T) (X 0) (mvpoly_poly_coeff_ne_zero_lem O σ) := fun x => by
  have e : σ (mvpolyPolyDef_146 T x) = mvpolyPolyDef_146 T x := σ.commutes ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_278 T) x⟩
  have m : ∀ y, y ∈ mvpoly_poly_coeff_ne_zero_lem O σ ↔ σ y ∈ O := fun _ => Iff.rfl
  refine ⟨(m _).2 (e.symm ▸ (h x).1), Iff.trans ?_ (h x).2⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, m, map_inv₀, e]

theorem sum_eq_lem_20 [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (E : IntermediateField (CoreArithmeticNs98 T) L)
    [FiniteDimensional (CoreArithmeticNs98 T) E] {O : ValuationSubring L} (hO : CurveReduction.Over (mvpolyPolyDef_146 T) (X 0) O) (σ : L ≃ₐ[CoreArithmeticNs98 T] L) :
    ∃ d : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → d a = σ a) ∧ ∀ (ι : E →ₐ[CoreArithmeticNs98 T] L) a, d (ι a) ∈ O ↔ ι a ∈ O := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (CoreArithmeticNs124 T) L := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsIntegral.isIntegral (R := CoreArithmeticNs98 T) x)
    let f : CoreArithmeticNs98 T →+* CoreArithmeticNs124 T := (algebraMap (CoreArithmeticNs98 T) L).codRestrict (CoreArithmeticNs124 T) fun b => polynomial_rings_mem_lem_56 b.2
    exact IsIntegral.isAlgebraic ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  let b := Module.finBasis (CoreArithmeticNs98 T) E
  let S : Set L := Set.range fun p : (E →ₐ[CoreArithmeticNs98 T] L) × Fin (Module.finrank (CoreArithmeticNs98 T) E) => p.1 (b p.2)
  have : FiniteDimensional (CoreArithmeticNs124 T) (IntermediateField.adjoin (CoreArithmeticNs124 T) S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have mem : ∀ (ι : E →ₐ[CoreArithmeticNs98 T] L) a, ι a ∈ IntermediateField.adjoin (CoreArithmeticNs124 T) S := fun ι a => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ι.commutes]
    exact mul_mem ((IntermediateField.adjoin (CoreArithmeticNs124 T) S).algebraMap_mem ⟨_, polynomial_rings_mem_lem_56 (b.repr a i).2⟩)
      (IntermediateField.subset_adjoin _ _ ⟨(ι, i), rfl⟩)
  obtain ⟨ι₁, h₁⟩ := polynomial_rings_iff_of_prime_lem_2 (inj_eq_lem_576 hT.1) X_prime (fun m hm d => by
    have := map_dvd constantCoeff d
    simp at this; exact hm this) (IntermediateField.adjoin (CoreArithmeticNs124 T) S) (polynomial_rings_prop_lem_790 hT.1 (polynomial_rings_prop_lem_1022 hO σ)) (polynomial_rings_prop_lem_790 hT.1 hO)
  obtain ⟨g₀, hg⟩ := artin_galois_eq_lem_4124 _ ι₁
  let σ₀ : L ≃ₐ[CoreArithmeticNs98 T] L := AlgEquiv.ofRingEquiv (f := g₀.toRingEquiv) fun x => g₀.commutes ⟨x, polynomial_rings_mem_lem_56 x.2⟩
  refine ⟨σ₀.trans σ, fun a ha => congrArg σ (g₀.commutes
    ⟨a, (CoreArithmeticNs124 T).algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩), fun ι a => ?_⟩
  have := h₁ ⟨_, mem ι a⟩
  rw [← hg] at this
  exact this.symm

theorem mvpoly_poly_exists_lem_126 : IsMvpolyPolyFinrankIffPred2 := by
  intro n L _ _ _ T hT E _ O I₀ hO hI
  classical
  have := hT.isAlgebraic_field
  let r : (E →ₐ[CoreArithmeticNs98 T] L) → (E →ₐ[CoreArithmeticNs98 T] L) → Prop := fun ι ι' => ∃ σ σ' : L ≃ₐ[CoreArithmeticNs98 T] L,
    (∀ a, IsAlgebraic ℚ a → σ a = σ' a) ∧ ι = tensor_liouville_le_lem_2 E σ ∧ ι' = tensor_liouville_le_lem_2 E σ'
  have IsMatrixSumEqPred2 : ∀ ι ι', r ι ι' → r ι' ι := fun _ _ ⟨σ, σ', a, b, c⟩ => ⟨σ', σ, fun x h => (a x h).symm, c, b⟩
  have orbit : ∀ ι, r ι ι ∧ ∃ f : (E →ₐ[CoreArithmeticNs98 T] L) → (E →ₐ[CoreArithmeticNs98 T] L), Function.Injective f ∧
      (∀ ι₀ a, f ι₀ a ∈ O ↔ ι₀ a ∈ O) ∧ ∀ ι', r ι ι' ↔ ∃ ι₀ ∈ I₀, f ι₀ = ι' := fun ι => by
    obtain ⟨σ₁, h₁⟩ := artin_galois_eq_lem_4124 E ι
    have e₁ : ι = tensor_liouville_le_lem_2 E σ₁ := AlgHom.ext fun a => (h₁ a).symm
    obtain ⟨d, artin_galois_eq_lem_276, h_step_hyp_47284⟩ := sum_eq_lem_20 hT E hO σ₁
    refine ⟨⟨σ₁, σ₁, fun _ _ => rfl, e₁, e₁⟩, fun ι₀ => d.toAlgHom.comp ι₀,
      fun a b h => AlgHom.ext fun x => d.injective (AlgHom.congr_fun h x), h_step_hyp_47284, fun ι' => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, σ', h, e, rfl⟩
      refine ⟨_, (hI _).2 ⟨((σ₁.trans σ.symm).trans σ').trans d.symm, fun a ha => ?_, rfl⟩, AlgHom.ext fun a => ?_⟩
      · change d.symm (σ' (σ.symm (σ₁ a))) = a
        rw [← h _ (polynomial_rings_eq_lem_6006 _ (polynomial_rings_eq_lem_6006 _ ha)), σ.apply_symm_apply, ← artin_galois_eq_lem_276 a ha, d.symm_apply_apply]
      · change d (d.symm (σ' (σ.symm (σ₁ a)))) = σ' a
        have : ι a = σ a := AlgHom.congr_fun e a
        rw [d.apply_symm_apply, h₁, this, σ.symm_apply_apply]
    · rintro ⟨ι₀, h₀, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := (hI _).1 h₀
      exact ⟨σ₁, τ.trans d, fun a ha => by rw [AlgEquiv.trans_apply, hτ a ha, artin_galois_eq_lem_276 a ha], e₁, rfl⟩
  refine ⟨fun ι => ?_, fun B hB => ?_⟩
  · obtain ⟨h, f, -, mvpolyPolyInjDef_2, hf⟩ := orbit ι
    obtain ⟨ι₀, h₀, rfl⟩ := (hf ι).1 h
    exact ⟨ι₀, h₀, mvpolyPolyInjDef_2 ι₀⟩
  · rw [← AlgHom.card (CoreArithmeticNs98 T) E L, mul_comm _ (Fintype.card _), ← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul r (fun ι _ => ?_) fun ι _ => ?_
    · obtain ⟨-, f, artin_galois_mem_lem_526, -, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective I₀ artin_galois_mem_lem_526]
      congr 1; ext ι'; simp [hf]
    · obtain ⟨-, f, artin_galois_mem_lem_526, mvpolyPolyInjDef_2, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective (B ∩ I₀) artin_galois_mem_lem_526]
      congr 1; ext ι'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨ι₀, h₀, rfl⟩ := (hf ι').1 (IsMatrixSumEqPred2 _ _ h')
        exact ⟨ι₀, ⟨hB _ h _ (mvpolyPolyInjDef_2 ι₀), h₀⟩, rfl⟩
      · rintro ⟨ι₀, ⟨h, h₀⟩, rfl⟩
        exact ⟨hB _ h _ fun a => (mvpolyPolyInjDef_2 ι₀ a).symm, IsMatrixSumEqPred2 _ _ ((hf _).2 ⟨ι₀, h₀, rfl⟩)⟩

end MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
