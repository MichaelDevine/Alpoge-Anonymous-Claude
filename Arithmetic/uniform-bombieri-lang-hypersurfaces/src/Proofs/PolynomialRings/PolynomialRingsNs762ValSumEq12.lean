import Proofs.PolynomialRings.PolynomialRingsNs762CountMvpolyPolySum
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace ArtinGaloisNs3042.PolynomialRingsNs762
open MvPolynomial IntermediateField PolynomialRingsNs
noncomputable section
variable {k Ω K ι σ τ : Type} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]

variable (k) in
def sum_eq_lem_12 (s : Set Ω) : IntermediateField k Ω := (algebraicClosure (adjoin k s) Ω).restrictScalars k
theorem polynomial_rings_iff_lem_268 {s : Set Ω} {a : Ω} : a ∈ sum_eq_lem_12 k s ↔ IsAlgebraic (adjoin k s) a := mem_algebraicClosure_iff
instance h_step_hyp_36982 [IsAlgClosed Ω] (s : Set Ω) : IsAlgClosed (sum_eq_lem_12 k s) :=
  (algebraicClosure.isAlgClosure (adjoin k s) Ω).isAlgClosed
theorem polynomial_rings_le_lem_486 {s s' : Set Ω} (h : s ⊆ sum_eq_lem_12 k s') : sum_eq_lem_12 k s ≤ sum_eq_lem_12 k s' := by
  intro a ha
  rw [polynomial_rings_iff_lem_268] at ha ⊢
  have hle : adjoin k s ≤ sum_eq_lem_12 k s' := adjoin_le_iff.mpr h
  have h1 : IsAlgebraic (sum_eq_lem_12 k s') a :=
    IsAlgebraic.tower_top_of_subalgebra_le (A := (adjoin k s).toSubalgebra) (B := (sum_eq_lem_12 k s').toSubalgebra) hle ha
  have h2 : IsAlgebraic (algebraicClosure (adjoin k s') Ω) a := h1
  exact h2.restrictScalars (adjoin k s')
theorem polynomial_rings_iff_lem_388 (j : Ω →ₐ[k] K) (s : Set Ω) (a : Ω) : j a ∈ sum_eq_lem_12 k (j '' s) ↔ a ∈ sum_eq_lem_12 k s := by
  rw [polynomial_rings_iff_lem_268, polynomial_rings_iff_lem_268, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap (adjoin k s) j) j j.injective (by ext; rfl)
theorem matrix_linear_eq_lem_1612 (j : Ω →ₐ[k] K) (s : Set Ω) : mvpoly_poly_eq_lem_4 k (j '' s) = mvpoly_poly_eq_lem_4 k s := by
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, ← adjoin_map]
  exact ((adjoin k s).equivMap j).trdeg_eq.symm
theorem polynomial_rings_eq_lem_2812 {s : Set Ω} (hs : s.Finite) : ∃ n : ℕ, mvpoly_poly_eq_lem_4 k s = n := by
  have : Algebra.EssFiniteType k (adjoin k s) := essFiniteType_iff.mpr (fg_adjoin_of_finite hs)
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (adjoin k s))
theorem polynomial_rings_eq_lem_4960 (s s' : Set Ω) : mvpoly_poly_eq_lem_4 k (s ∪ s') = mvpoly_poly_eq_lem_4 k s + mvpoly_poly_eq_lem_4 (adjoin k s) s' := by
  have : FaithfulSMul (adjoin k s) (adjoin (adjoin k s) s') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  unfold mvpoly_poly_eq_lem_4
  rw [trdeg_add_eq k (adjoin k s) (A := adjoin (adjoin k s) s'), ← adjoin_adjoin_left]
  rfl
theorem polynomial_rings_le_lem_1798 {s s' : Set Ω} (h : s ⊆ sum_eq_lem_12 k s') : mvpoly_poly_eq_lem_4 k s ≤ mvpoly_poly_eq_lem_4 k s' := by
  let E := adjoin k s'
  let L := algebraicClosure E Ω
  have hle : ∀ x ∈ adjoin k s, x ∈ L := fun _ hx => (adjoin_le_iff.mpr h : adjoin k s ≤ sum_eq_lem_12 k s') hx
  let f : adjoin k s →ₐ[k] L :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)
  have h1 : mvpoly_poly_eq_lem_4 k s ≤ Algebra.trdeg k L := trdeg_le_of_injective f hf
  have : FaithfulSMul k E := (faithfulSMul_iff_algebraMap_injective k E).mpr (algebraMap k E).injective
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have h2 : Algebra.trdeg k E + Algebra.trdeg E L = Algebra.trdeg k L := trdeg_add_eq k E
  rw [trdeg_eq_zero (R := E) (A := L), add_zero] at h2
  exact h1.trans h2.ge
theorem polynomial_rings_le_lem_1196 {E E' : IntermediateField k Ω} (h : E ≤ E') (s : Set Ω) : mvpoly_poly_eq_lem_4 E' s ≤ mvpoly_poly_eq_lem_4 E s := by
  set A := adjoin E' s
  let t : Set A := Subtype.val ⁻¹' s
  have htop : adjoin E' t = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact le_antisymm (adjoin_le_iff.mpr fun x hx => subset_adjoin E' s hx.1)
      (adjoin_le_iff.mpr fun x hx => subset_adjoin E' _ ⟨hx, subset_adjoin E' s hx⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin E' t) A := by
    rw [← isAlgebraic_adjoin_iff_top]
    constructor
    intro x
    have hx : x ∈ adjoin E' t := htop ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin E' t)
  have : FaithfulSMul E' A := (faithfulSMul_iff_algebraMap_injective E' A).mpr (algebraMap E' A).injective
  obtain ⟨b, hbt, hb⟩ := exists_isTranscendenceBasis_subset (R := E') t
  let : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_61992 : AlgebraicIndependent E (fun x : b => ((x : A) : Ω)) :=
    (hb.1.map' (f := A.val) Subtype.val_injective).restrictScalars (RingHom.injective _)
  let f : b → adjoin E s := fun x => ⟨((x : A) : Ω), subset_adjoin E s (hbt x.2)⟩
  have hf : AlgebraicIndependent E f := AlgebraicIndependent.of_comp (adjoin E s).val h_step_hyp_61992
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, ← hb.cardinalMk_eq_trdeg]
  exact hf.cardinalMk_le_trdeg
theorem polynomial_rings_eq_lem_6164 (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic R S] :
    Algebra.trdeg S A = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := R) (A := S), zero_add]

theorem polynomial_rings_eq_lem_6630 (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic S A] :
    Algebra.trdeg R S = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := S) (A := A), add_zero]

theorem polynomial_rings_eq_lem_6992 (s₀ s : Set Ω) : mvpoly_poly_eq_lem_4 (sum_eq_lem_12 k s₀) s = mvpoly_poly_eq_lem_4 (adjoin k s₀) s := by
  set E := adjoin k s₀
  set L := sum_eq_lem_12 k s₀
  have h_finrank_le_hyp_168 : E ≤ L := fun x hx => polynomial_rings_iff_lem_268.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))
  let _ : Algebra E L := (IntermediateField.inclusion h_finrank_le_hyp_168).toRingHom.toAlgebra
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E L := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E L Ω) Subtype.val_injective).1 (polynomial_rings_iff_lem_268.1 x.2)⟩
  set F := IntermediateField.adjoin L s
  set F' := IntermediateField.adjoin E s
  have hle : F' ≤ F.restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L s hx
  let _ : Algebra F' F := ((IntermediateField.inclusion hle).toRingHom : F' →+* F).toAlgebra
  have : IsScalarTower E F' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hF : F.toSubfield ≤ (algebraicClosure F' Ω).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨y, rfl⟩ | hx)
    · exact mem_algebraicClosure_iff.2 ((polynomial_rings_iff_lem_268.1 y.2).tower_top F')
    · exact mem_algebraicClosure_iff.2
        (isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin E s hx⟩ : F'))
  have : Algebra.IsAlgebraic F' F := ⟨fun z =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F' F Ω) Subtype.val_injective).1
      (mem_algebraicClosure_iff.1 (hF z.2))⟩
  unfold mvpoly_poly_eq_lem_4
  rw [polynomial_rings_eq_lem_6164 E L F, ← polynomial_rings_eq_lem_6630 E F' F]
theorem polynomial_rings_eq_zero_lem_106 (s : Set Ω) : s ⊆ sum_eq_lem_12 k s := fun a ha =>
  polynomial_rings_iff_lem_268.2 (isAlgebraic_algebraMap (⟨a, subset_adjoin k s ha⟩ : adjoin k s))

theorem polynomial_rings_eq_zero_lem_44 {n : ℕ} {x : Cardinal} (h : (n : Cardinal) + x ≤ n) : x = 0 := by
  have hx : x < Cardinal.aleph0 := (le_add_self.trans h).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have : n + m ≤ n := by exact_mod_cast h
  have : m = 0 := by omega
  simp [this]

theorem polynomial_rings_eq_lem_4608 {s s' : Set Ω} (hs' : s'.Finite) (h : s ⊆ sum_eq_lem_12 k s') (ht : mvpoly_poly_eq_lem_4 k s' ≤ mvpoly_poly_eq_lem_4 k s) : sum_eq_lem_12 k s = sum_eq_lem_12 k s' := by
  refine le_antisymm (polynomial_rings_le_lem_486 h) (polynomial_rings_le_lem_486 ?_)
  obtain ⟨n, hn⟩ := polynomial_rings_eq_lem_2812 (k := k) hs'
  have hss : mvpoly_poly_eq_lem_4 k s = n := le_antisymm (hn ▸ polynomial_rings_le_lem_1798 h) (hn ▸ ht)
  have hu : mvpoly_poly_eq_lem_4 k (s ∪ s') ≤ mvpoly_poly_eq_lem_4 k s' :=
    polynomial_rings_le_lem_1798 (Set.union_subset h (polynomial_rings_eq_zero_lem_106 s'))
  rw [polynomial_rings_eq_lem_4960, hss, hn] at hu
  have h0 : mvpoly_poly_eq_lem_4 (adjoin k s) s' = 0 := polynomial_rings_eq_zero_lem_44 hu
  have halg : Algebra.IsAlgebraic (adjoin k s) (adjoin (adjoin k s) s') :=
    trdeg_eq_zero_iff.1 h0
  intro a ha
  exact polynomial_rings_iff_lem_268.2 ((IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic _ _).1 halg a ha)
theorem artin_galois_mem_lem_1382 [CharZero k] [IsAlgClosed Ω] (E : IntermediateField k Ω) {a : Ω} (ha : IsAlgebraic E a)
    (h : ∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → φ a = a) : a ∈ E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hsep : IsSeparable E a := (minpoly.irreducible ha.isIntegral).separable
  have hc := ArtinGaloisNs3042.D.finrank_ncard_abs_eq_lem (k := E) (Ω := Ω) (fun _ : Unit => a) (fun _ => hsep)
  have h_closed_hyp_32 : {y' : Unit → Ω | ∃ τ : Ω ≃ₐ[E] Ω, y' = τ ∘ fun _ => a} = {fun _ => a} := by
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      funext u
      exact h (τ.restrictScalars k) fun x hx => τ.commutes ⟨x, hx⟩
    · rintro rfl
      exact ⟨AlgEquiv.refl, rfl⟩
  rw [h_closed_hyp_32, Set.ncard_singleton, Set.range_const] at hc
  have hbot : adjoin E {a} = ⊥ := IntermediateField.finrank_eq_one_iff.mp hc.symm
  have ha' : a ∈ (⊥ : IntermediateField E Ω) := hbot ▸ mem_adjoin_simple_self E a
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp ha'
  exact x.2
theorem polynomial_rings_mem_of_poly_lem_2 [IsAlgClosed Ω] (E : IntermediateField k Ω) {g r : Ω} (hg : IsAlgebraic E g)
    (hr : Polynomial.aeval r (minpoly E g) = 0) : ∃ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) ∧ φ g = r := by
  let L := algebraicClosure E Ω
  have : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosed L := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have h_ideal_mem_hyp_64 : g ∈ L := mem_algebraicClosure_iff.2 hg
  have h_finrank_lt_hyp_32 : r ∈ L :=
    mem_algebraicClosure_iff.2 ⟨minpoly E g, minpoly.ne_zero hg.isIntegral, hr⟩
  have artin_galois_exists_of_submodule_matrix_lem : minpoly E (⟨g, h_ideal_mem_hyp_64⟩ : L) = minpoly E g :=
    (minpoly.algebraMap_eq (algebraMap L Ω).injective _).symm
  have h_poly_hyp_6 : Polynomial.aeval (⟨r, h_finrank_lt_hyp_32⟩ : L) (minpoly E (⟨g, h_ideal_mem_hyp_64⟩ : L)) = 0 := by
    rw [artin_galois_exists_of_submodule_matrix_lem]
    apply (algebraMap L Ω).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hr
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := L) (K := L)
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) h_poly_hyp_6
  let τ : L ≃ₐ[E] L := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  obtain ⟨τ', hτ'⟩ := D.artin_galois_eq_lem_542 L τ
  refine ⟨τ'.restrictScalars k, fun x hx => ?_, ?_⟩
  · simpa using τ'.commutes ⟨x, hx⟩
  · have := hτ' ⟨g, h_ideal_mem_hyp_64⟩
    simp only [τ, AlgEquiv.ofBijective_apply, hψ] at this
    simpa using this
theorem val_mem_lem_90 [IsAlgClosed Ω] (E : IntermediateField k Ω) {g : Ω} (hg : IsAlgebraic E g) (h0 : g ≠ 0) :
    ∃ (n : ℕ) (g' : Ω), 0 < n ∧ g' ∈ E ∧ g' ≠ 0 ∧ ∀ O : ValuationSubring Ω,
      (∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → O.valuation (φ g) = O.valuation g) → O.valuation g' = O.valuation g ^ n := by
  classical
  have hi : IsIntegral E g := hg.isIntegral
  set p := (minpoly E g).map (algebraMap E Ω) with hp
  have mvpoly_poly_submodule_exists_lem_6 : p.Splits := IsAlgClosed.splits p
  refine ⟨(minpoly E g).natDegree, algebraMap E Ω ((minpoly E g).coeff 0), minpoly.natDegree_pos hi,
    SetLike.coe_mem _, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (algebraMap E Ω).injective).2 (minpoly.coeff_zero_ne_zero hi h0)
  intro O hO
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ r ∈ p.roots, O.valuation r = O.valuation g := by
    intro r hr
    have hr' : Polynomial.aeval r (minpoly E g) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots'.1 hr).2
    obtain ⟨φ, h_step_hyp_46572, hφ⟩ := polynomial_rings_mem_of_poly_lem_2 E hg hr'
    rw [← hφ]
    exact hO φ h_step_hyp_46572
  have hc : algebraMap E Ω ((minpoly E g).coeff 0) = (-1) ^ p.natDegree * p.roots.prod := by
    rw [← Polynomial.coeff_map]
    exact mvpoly_poly_submodule_exists_lem_6.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hcard : Multiset.card p.roots = (minpoly E g).natDegree := by
    rw [← mvpoly_poly_submodule_exists_lem_6.natDegree_eq_card_roots, hp, Polynomial.natDegree_map]
  rw [hc, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_congr rfl witt_subspace_prop_of_mvpoly_poly_lem_138, Multiset.map_const', Multiset.prod_replicate, hcard]

theorem polynomial_rings_ne_zero_lem_106 [Finite ι] (y : ι → Ω) : (linear_recurrence_le_lem y).Finite :=
  (Set.finite_range fun p : ι × ι => y p.1 / y p.2).subset fun _ ⟨i, j, h⟩ => ⟨(i, j), h.symm⟩
theorem convex_measure_prop_of_zmod_lem_308 (y : ι → Ω) {c : Ω} (hc : c ≠ 0) : linear_recurrence_le_lem (c • y) = linear_recurrence_le_lem y := by
  ext a
  simp only [linear_recurrence_le_lem, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
theorem polynomial_rings_exists_lem_498 (j : Ω →ₐ[k] K) (y : ι → Ω) : linear_recurrence_le_lem (j ∘ y) = j '' linear_recurrence_le_lem y := by
  ext a
  simp only [linear_recurrence_le_lem, Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, i', rfl⟩
    exact ⟨y i / y i', ⟨i, i', rfl⟩, map_div₀ j _ _⟩
  · rintro ⟨b, ⟨i, i', rfl⟩, rfl⟩
    exact ⟨i, i', map_div₀ j _ _⟩
theorem polynomial_rings_ne_zero_lem_424 (φ : Ω →ₐ[k] Ω) (y : ι → Ω) (h : ∀ a ∈ linear_recurrence_le_lem y, φ a = a) :
    ∃ t : Ω, t ≠ 0 ∧ φ ∘ y = t • y := by
  by_cases hy : ∃ j, y j ≠ 0
  · obtain ⟨j, hj⟩ := hy
    have h_step_hyp_37758 : φ (y j) ≠ 0 := (map_ne_zero φ).mpr hj
    refine ⟨φ (y j) / y j, div_ne_zero h_step_hyp_37758 hj, ?_⟩
    funext i
    have hi : φ (y i / y j) = y i / y j := h _ ⟨i, j, rfl⟩
    rw [map_div₀] at hi
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_div_iff h_step_hyp_37758 hj] at hi
    field_simp
    linear_combination hi
  · push Not at hy
    refine ⟨1, one_ne_zero, ?_⟩
    funext i
    simp [hy i]
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_164 {L : Type} [Field L] [Algebra k L] {y : σ → L}
    {a : MvPolynomial σ k} (ha : a ∈ polyIdealPrimeDef k y) : aeval y a = 0 :=
  RingHom.mem_ker.mp ha

theorem ideal_inj_eq_lem_2 {L : Type} [Field L] [Algebra k L] (y : σ → L) :
    Function.Injective
      (Ideal.Quotient.liftₐ (polyIdealPrimeDef k y) (aeval y) fun _ => polynomial_rings_eq_zero_of_mvpoly_poly_lem_164) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hq)

theorem ideal_eq_lem_418 {L : Type} [Field L] [Algebra k L] (y : σ → L) (s : σ) :
    Ideal.Quotient.liftₐ (polyIdealPrimeDef k y) (aeval y) (fun _ => polynomial_rings_eq_zero_of_mvpoly_poly_lem_164)
      (Ideal.Quotient.mk _ (X s)) = y s :=
  aeval_X y s

theorem MvpolyPolyStruct6 {x : σ → Ω} {x' : σ → K} (h : polyIdealPrimeDef k x = polyIdealPrimeDef k x') : ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra k K₀)
    (x₀ : σ → K₀) (j : K₀ →ₐ[k] Ω) (j' : K₀ →ₐ[k] K), j ∘ x₀ = x ∧ j' ∘ x₀ = x' := by
  have : (polyIdealPrimeDef k x).IsPrime := RingHom.ker_isPrime _
  let e := Ideal.quotientEquivAlgOfEq k h
  let g := (Ideal.Quotient.liftₐ (polyIdealPrimeDef k x') (aeval x')
    fun _ => polynomial_rings_eq_zero_of_mvpoly_poly_lem_164).comp e.toAlgHom
  have hg : Function.Injective g := by
    rw [AlgHom.coe_comp]
    exact (ideal_inj_eq_lem_2 x').comp e.injective
  refine ⟨FractionRing (MvPolynomial σ k ⧸ polyIdealPrimeDef k x), inferInstance, inferInstance,
    fun s => algebraMap (MvPolynomial σ k ⧸ polyIdealPrimeDef k x) (FractionRing (MvPolynomial σ k ⧸ polyIdealPrimeDef k x))
      (Ideal.Quotient.mk (polyIdealPrimeDef k x) (X s)),
    IsFractionRing.liftAlgHom (ideal_inj_eq_lem_2 x), IsFractionRing.liftAlgHom hg, ?_, ?_⟩
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact ideal_eq_lem_418 x s
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    change g (Ideal.Quotient.mk (polyIdealPrimeDef k x) (X s)) = x' s
    simp only [g, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk]
    exact ideal_eq_lem_418 x' s

theorem norm_iff_lem [IsAlgClosed K] {x : σ → Ω} {x' : σ → K} (h : polyIdealPrimeDef k x ≤ polyIdealPrimeDef k x') : ∃ (O : ValuationSubring Ω) (hO : Over k O)
    (hx : ∀ s, x s ∈ O) (ξ : O →+* K), (∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c) ∧ (∀ s, ξ ⟨x s, hx s⟩ = x' s) ∧
      ∀ a : O, ξ a = 0 ↔ O.valuation a < 1 := by
  let f : MvPolynomial σ k →+* Ω := (aeval x : MvPolynomial σ k →ₐ[k] Ω).toRingHom
  have det_exists_lem_30 : RingHom.ker f ≤ RingHom.ker (aeval x' : MvPolynomial σ k →ₐ[k] K).toRingHom := h
  let g : MvPolynomial σ k ⧸ RingHom.ker f →+* K := Ideal.Quotient.lift _ (aeval x').toRingHom det_exists_lem_30
  let h_poly_hyp_58 : f.range →+* K := g.comp (RingHom.quotientKerEquivRange f).symm.toRingHom
  have h_step_hyp_19986 : ∀ P, h_poly_hyp_58 ⟨f P, f.mem_range_self P⟩ = aeval x' P := by
    intro P
    have hP : (RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩ = Ideal.Quotient.mk _ P := by
      rw [RingEquiv.symm_apply_eq]; rfl
    change g ((RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩) = _
    rw [hP]
    rfl
  obtain ⟨O, hR, ξ, hξ, hmax⟩ := val_iff_lem_320 f.range h_poly_hyp_58
  have hO : Over k O := fun c => by
    have := hR (f.mem_range_self (C c))
    simpa [f] using this
  have hx : ∀ s, x s ∈ O := fun s => by
    have := hR (f.mem_range_self (X s))
    simpa [f] using this
  refine ⟨O, hO, hx, ξ, fun c => ?_, fun s => ?_, hmax⟩
  · have := hξ ⟨f (C c), f.mem_range_self (C c)⟩
    rw [h_step_hyp_19986] at this
    simpa [f] using this
  · have := hξ ⟨f (X s), f.mem_range_self (X s)⟩
    rw [h_step_hyp_19986] at this
    simpa [f] using this
theorem polynomial_rings_mem_of_mvpoly_poly_lem_52 {O : ValuationSubring Ω} (hO : Over k O) (ξ : O →+* K) (hξ : ∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c)
    {x : σ → Ω} (hx : ∀ s, x s ∈ O) (P : MvPolynomial σ k) :
    ∃ h : aeval x P ∈ O, ξ ⟨_, h⟩ = aeval (fun s => ξ ⟨x s, hx s⟩) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : aeval x (C c : MvPolynomial σ k) ∈ O := by rw [aeval_C]; exact hO c
    refine ⟨hc, ?_⟩
    have e : (⟨aeval x (C c : MvPolynomial σ k), hc⟩ : O) = ⟨_, hO c⟩ := Subtype.ext (aeval_C _ _)
    rw [e, hξ, aeval_C]
  | add p q ihp ihq =>
    obtain ⟨hp, tensor_liouville_eq_lem⟩ := ihp
    obtain ⟨hq, eq⟩ := ihq
    have hpq : aeval x (p + q) ∈ O := by rw [map_add]; exact add_mem hp hq
    refine ⟨hpq, ?_⟩
    have e : (⟨aeval x (p + q), hpq⟩ : O) = ⟨_, hp⟩ + ⟨_, hq⟩ := Subtype.ext (map_add _ _ _)
    rw [e, map_add, tensor_liouville_eq_lem, eq, map_add]
  | mul_X p n ihp =>
    obtain ⟨hp, tensor_liouville_eq_lem⟩ := ihp
    have hpn : aeval x (p * X n) ∈ O := by rw [map_mul, aeval_X]; exact mul_mem hp (hx n)
    refine ⟨hpn, ?_⟩
    have e : (⟨aeval x (p * X n), hpn⟩ : O) = ⟨_, hp⟩ * ⟨x n, hx n⟩ := by
      apply Subtype.ext; simp only [map_mul, aeval_X]; rfl
    rw [e, map_mul, tensor_liouville_eq_lem, map_mul, aeval_X]
theorem polynomial_rings_exists_lem_518 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra Ω K)
    (_ : IsScalarTower k Ω K) (_ : IsAlgClosed K) (t : Fin 2 → K), AlgebraicIndependent Ω t := by
  let R := MvPolynomial (Fin 2) Ω
  let L := FractionRing R
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom Ω R (AlgebraicClosure L) ∘ X, ?_⟩
  refine (MvPolynomial.algebraicIndependent_X (R := Ω) (σ := Fin 2)).map' ?_
  have h : (algebraMap R (AlgebraicClosure L) : R → AlgebraicClosure L) =
      algebraMap L (AlgebraicClosure L) ∘ algebraMap R L := by
    rw [IsScalarTower.algebraMap_eq R L (AlgebraicClosure L), RingHom.coe_comp]
  rw [IsScalarTower.coe_toAlgHom', h]
  exact (algebraMap L (AlgebraicClosure L)).injective.comp (IsFractionRing.injective R L)

section val
variable [Fintype ι] [Fintype σ]
theorem mono_val_eq_lem_2 (O : ValuationSubring Ω) (c : Ω) (y : ι → Ω) : valDef_34 O (c • y) = O.valuation c * valDef_34 O y := by
  have hmono : Monotone fun x : O.ValueGroup => O.valuation c * x := fun _ _ h => by
    simp only
    gcongr
  simp only [valDef_34, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (Finset.apply_sup_eq_sup_comp (fun x : O.ValueGroup => O.valuation c * x)
    (fun _ _ => hmono.map_max) (mul_zero _)).symm
theorem val_exists_lem_128 (O : ValuationSubring Ω) {y : ι → Ω} (hy : y ≠ 0) : ∃ j, y j ≠ 0 ∧ valDef_34 O y = O.valuation (y j) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => O.valuation (y i))
  refine ⟨j, fun h0 => hi₀ ?_, hj⟩
  have hle : O.valuation (y i₀) ≤ O.valuation (y j) :=
    hj ▸ Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i₀)
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
theorem polynomial_rings_eq_of_surj_lem_8 {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation K Γ) (w : Valuation K Γ')
    (core_arithmetic_eq_lem_15176 : Function.Surjective v) (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    ∃ f : Γ →*₀ Γ', StrictMono f ∧ ∀ a, f (v a) = w a := by
  choose s hs using core_arithmetic_eq_lem_15176
  have hf : ∀ a, w (s (v a)) = w a := fun a =>
    le_antisymm ((h _ _).1 (hs (v a)).le) ((h _ _).1 (hs (v a)).ge)
  refine ⟨{ toFun := fun x => w (s x), map_zero' := ?_, map_one' := ?_, map_mul' := ?_ }, ?_, hf⟩
  · simpa using hf 0
  · simpa using hf 1
  · intro x y
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a * v b)) = w (s (v a)) * w (s (v b))
    rw [← map_mul, hf, hf, hf, map_mul]
  · intro x y hxy
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a)) < w (s (v b))
    rw [hf, hf]
    exact not_le.1 fun hle => not_le.2 hxy ((h b a).2 hle)

theorem val_iff_lem_318 (j : K →+* Ω) (O : ValuationSubring Ω) (a b : K) :
    (O.comap j).valuation a ≤ (O.comap j).valuation b ↔ O.valuation (j a) ≤ O.valuation (j b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h_step_hyp_15650 : j b ≠ 0 := (map_ne_zero j).2 hb
    rw [← div_le_one₀ (((O.comap j).valuation.pos_iff).2 hb), ← div_le_one₀ ((O.valuation.pos_iff).2 h_step_hyp_15650),
      ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap, map_div₀]

theorem core_arithmetic_exists_lem_738 (j : K →+* Ω) (O : ValuationSubring Ω) : ∃ f : (O.comap j).ValueGroup →*₀ O.ValueGroup, StrictMono f ∧
    ∀ a, f ((O.comap j).valuation a) = O.valuation (j a) :=
  polynomial_rings_eq_of_surj_lem_8 _ (O.valuation.comap j) (O.comap j).valuation_surjective
    (val_iff_lem_318 j O)
theorem polynomial_rings_eq_of_val_lem_10 (j : K →+* Ω) (O : ValuationSubring Ω) (f : (O.comap j).ValueGroup →*₀ O.ValueGroup)
    (hf : StrictMono f) (core_arithmetic_eq_lem_15176 : ∀ a, f ((O.comap j).valuation a) = O.valuation (j a)) {ν : Type} [Fintype ν] (a : ν → K) :
    f (valDef_34 (O.comap j) a) = valDef_34 O (j ∘ a) := by
  have hbot : f ⊥ = ⊥ := by
    have h0 : (⊥ : (O.comap j).ValueGroup) = 0 := le_antisymm bot_le zero_le
    have h1 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
    rw [h0, h1, map_zero]
  unfold valDef_34
  rw [Finset.apply_sup_eq_sup_comp f (fun x y => hf.monotone.map_sup x y) hbot]
  exact Finset.sup_congr rfl fun i _ => core_arithmetic_eq_lem_15176 (a i)

theorem val_iff_lem_28 (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (a' : σ → K) (p p' : ℕ) (g : K) :
    valDef_34 (O.comap j) a' ^ p' = valDef_34 (O.comap j) a ^ p * (O.comap j).valuation g ↔
      valDef_34 O (j ∘ a') ^ p' = valDef_34 O (j ∘ a) ^ p * O.valuation (j g) := by
  obtain ⟨f, hf, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_exists_lem_738 j O
  rw [← polynomial_rings_eq_of_val_lem_10 j O f hf core_arithmetic_eq_lem_15176 a, ← polynomial_rings_eq_of_val_lem_10 j O f hf core_arithmetic_eq_lem_15176 a', ← core_arithmetic_eq_lem_15176 g, ← map_pow, ← map_pow, ← map_mul]
  exact hf.injective.eq_iff.symm
theorem val_sum_le_lem_16 (O : ValuationSubring Ω) (hO : Over k O) (c : ι → k) (t : ι → Ω) :
    O.valuation (∑ i, c i • t i) ≤ valDef_34 O t := by
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  calc O.valuation (algebraMap k Ω (c i)) * O.valuation (t i) ≤ 1 * O.valuation (t i) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (hO (c i))) _
    _ = O.valuation (t i) := one_mul _
    _ ≤ valDef_34 O t := Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)

theorem val_iff_lem_162 (O : ValuationSubring Ω) (y : ι → Ω) : valDef_34 O y ≤ 1 ↔ ∀ i, y i ∈ O := by
  simp [valDef_34, Finset.sup_le_iff, ValuationSubring.valuation_le_one_iff]

theorem polynomial_rings_eq_lem_1086 (O : ValuationSubring Ω) (y : ι → Ω) {d : ℕ} (hd : 0 < d) :
    max 1 (valDef_34 O fun i => y i ^ d) = max 1 (valDef_34 O y) ^ d := by
  have hmono : Monotone fun x : O.ValueGroup => x ^ d := fun a b h => pow_le_pow_left' h d
  have hsup : valDef_34 O (fun i => y i ^ d) = valDef_34 O y ^ d := by
    unfold valDef_34
    simp only [map_pow]
    exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : O.ValueGroup => x ^ d) hmono
      (by simp [bot_eq_zero, zero_pow hd.ne'])).symm
  rw [hsup, hmono.map_max, one_pow]

theorem polynomial_rings_iff_lem_476 (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (b : σ → K) :
    valDef_34 (O.comap j) a ≤ max 1 (valDef_34 (O.comap j) b) ↔ valDef_34 O (j ∘ a) ≤ max 1 (valDef_34 O (j ∘ b)) := by
  obtain ⟨f, hf, hfv⟩ := core_arithmetic_exists_lem_738 j O
  have key : ∀ {τ : Type} [Fintype τ] (y : τ → K), f (valDef_34 (O.comap j) y) = valDef_34 O (j ∘ y) := by
    intro τ _ y
    unfold valDef_34
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder f hf.monotone (by simp [bot_eq_zero])]
    simp [Function.comp_def, hfv]
  rw [← hf.le_iff_le, hf.monotone.map_max, map_one, key, key]

theorem polynomial_rings_prop_lem_504 {v : σ → Ω} {t : ι → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O v ≤ 1 →
    valDef_34 O t ≤ 1) (i : ι) : IsIntegral (Algebra.adjoin k (Set.range v)) (t i) := by
  refine (D.artin_galois_mem_lem_652 _ _).2 fun O hO => ?_
  have hk : Over k O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
  have core_arithmetic_eq_lem_15176 : valDef_34 O v ≤ 1 := (val_iff_lem_162 O v).2 fun a => hO _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  exact (val_iff_lem_162 O t).1 (h O hk core_arithmetic_eq_lem_15176) i

theorem polynomial_rings_prop_lem_846 {m : ℕ} (v : Fin m → Ω) (h : mvpoly_poly_eq_lem_4 k (Set.range v) = m) :
    AlgebraicIndependent k v := by
  rw [D.card_exists_lem_116] at h
  let f := Ideal.kerLiftAlg (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective _
  let A := MvPolynomial (Fin m) k ⧸ RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have : Nontrivial A := ⟨⟨0, 1, fun h0 => by simpa using congrArg f h0⟩⟩
  have : NoZeroDivisors A := hf.noZeroDivisors f (map_zero f) (map_mul f)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  let x : Fin m → A := fun a => Ideal.Quotient.mk _ (X a)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin k (Set.range x) := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨p, ?_⟩
      have := MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ k (RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)))
      exact (congrArg (fun g : MvPolynomial (Fin m) k →ₐ[k] A => g p) this).symm
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range x))
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
    (by rw [show Algebra.trdeg k A = m from h]; simp)
  have core_arithmetic_eq_lem_15176 : f ∘ x = v := by
    funext a
    simp [f, x]
  rw [← core_arithmetic_eq_lem_15176]
  exact hb.1.map' hf

theorem finrank_lt_lem_32 {m : ℕ} {v : Fin m → Ω} {t : ι → Ω}
    (core_arithmetic_eq_lem_15176 : ∀ a, v a ∈ adjoin k (Set.range t)) (ht : ∀ i, IsIntegral (Algebra.adjoin k (Set.range v)) (t i)) :
    mvpoly_poly_eq_lem_4 k (Set.range v) = mvpoly_poly_eq_lem_4 k (Set.range t) ∧ 0 < (adjoin k (Set.range v)).relfinrank (adjoin k (Set.range t)) := by
  have hle : adjoin k (Set.range v) ≤ adjoin k (Set.range t) := adjoin_le_iff.2 (Set.range_subset_iff.2 core_arithmetic_eq_lem_15176)
  have hsub : Algebra.adjoin k (Set.range v) ≤ (adjoin k (Set.range v)).toSubalgebra :=
    algebra_adjoin_le_adjoin k _
  let : Algebra (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) :=
    (Subalgebra.inclusion hsub).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : ∀ i, IsIntegral (adjoin k (Set.range v)) (t i) := fun i => (ht i).tower_top
  refine ⟨le_antisymm (polynomial_rings_le_lem_1798 ?_) (polynomial_rings_le_lem_1798 ?_), ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact polynomial_rings_iff_lem_268.2 (isAlgebraic_algebraMap (⟨v a, core_arithmetic_eq_lem_15176 a⟩ : adjoin k (Set.range t)))
  · rintro _ ⟨i, rfl⟩
    exact polynomial_rings_iff_lem_268.2 (hint i).isAlgebraic
  · rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle]
    have : FiniteDimensional (adjoin k (Set.range v)) (adjoin (adjoin k (Set.range v)) (Set.range t)) :=
      finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
    exact Module.finrank_pos

theorem finrank_eq_lem_76 [Infinite k] (t t' : ι → Ω) (h : polyIdealPrimeDef k t' = polyIdealPrimeDef k t) (ht : ∀ i, t' i ∈ adjoin k (Set.range t)) {d M : ℕ}
    (hd : 0 < d) (hM : mvpoly_poly_eq_lem_4 k (Set.range t) = M)
    (core_arithmetic_eq_lem_15176 : ∀ O : ValuationSubring Ω, Over k O → max 1 (valDef_34 O t') = max 1 (valDef_34 O t) ^ d) :
    (adjoin k (Set.range t')).relfinrank (adjoin k (Set.range t)) = d ^ M := by
  classical
  set E := adjoin k (Set.range t) with hE
  have prop_fld_1538 : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k Ω) (Set.range t) = M := by
    have h0 : mvpoly_poly_eq_lem_4 k (∅ : Set Ω) = 0 := by
      unfold mvpoly_poly_eq_lem_4
      rw [adjoin_empty]
      exact trdeg_eq_zero
    have := polynomial_rings_eq_lem_4960 (k := k) (∅ : Set Ω) (Set.range t)
    rwa [Set.empty_union, h0, zero_add, adjoin_empty, hM, eq_comm] at this
  obtain ⟨u, h_step_hyp_782, h_step_hyp_19422⟩ := D.artin_galois_le_of_submodule_lem_12 ⊥ t prop_fld_1538
  have hu : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O t ≤ max 1 (valDef_34 O u) := fun O hO =>
    h_step_hyp_19422 O fun c => by
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 c.2
      change (c : Ω) ∈ O
      rw [← hx]
      exact hO x
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (h_step_hyp_782 a)
  let u' : Fin M → Ω := fun a => ∑ i, c a i • t' i
  obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := MvpolyPolyStruct6 h.symm
  let u₀ : Fin M → K₀ := fun a => ∑ i, c a i • x₀ i
  have h_step_hyp_53842 : ⇑j ∘ u₀ = u := by
    funext a
    simp only [Function.comp_apply, u₀, map_sum, map_smul, ← hc a]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj, Function.comp_apply]
  have h_step_hyp_53740 : ⇑j' ∘ u₀ = u' := by
    funext a
    simp only [Function.comp_apply, u₀, u', map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj', Function.comp_apply]
  have hu' : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O t' ≤ max 1 (valDef_34 O u') := by
    intro O hO
    let : Algebra K₀ Ω := j.toRingHom.toAlgebra
    obtain ⟨O₁, h_step_hyp_29690, -⟩ := sum_eq_lem_2034 (O.comap j'.toRingHom) (Empty.elim : Empty → Ω)
      algebraicIndependent_empty_type
    have hk : Over k O₁ := fun c => by
      have hc₀ : algebraMap k K₀ c ∈ O.comap j'.toRingHom := by
        change j' (algebraMap k K₀ c) ∈ O
        rw [AlgHom.commutes]
        exact hO c
      rw [← h_step_hyp_29690] at hc₀
      change j (algebraMap k K₀ c) ∈ O₁ at hc₀
      rwa [AlgHom.commutes] at hc₀
    have h1 := hu O₁ hk
    rw [← hj, ← h_step_hyp_53842] at h1
    have h2 := (polynomial_rings_iff_lem_476 (algebraMap K₀ Ω) O₁ x₀ u₀).2 h1
    rw [h_step_hyp_29690] at h2
    rw [← hj', ← h_step_hyp_53740]
    exact (polynomial_rings_iff_lem_476 j'.toRingHom O x₀ u₀).1 h2
  have h_mem_hyp_2556 : ∀ i, t i ∈ E := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have h_mem_hyp_1296 : ∀ a, u a ∈ E := fun a => hc a ▸ sum_mem fun i _ => E.toSubalgebra.smul_mem (h_mem_hyp_2556 i) _
  have hut : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O u ≤ 1 → valDef_34 O t ≤ 1 := fun O hO h1 =>
    (hu O hO).trans (max_le le_rfl h1)
  obtain ⟨h_step_hyp_51284, h_step_hyp_32518⟩ := finrank_lt_lem_32 h_mem_hyp_1296 (polynomial_rings_prop_lem_504 hut)
  have hui : AlgebraicIndependent k u := polynomial_rings_prop_lem_846 u (h_step_hyp_51284.trans hM)
  let w : Fin M → Ω := fun a => u a ^ d
  have h_val_hyp_36 : ∀ a, w a ∈ E := fun a => pow_mem (h_mem_hyp_1296 a) d
  have hwt : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O w ≤ 1 → valDef_34 O t ≤ 1 := fun O hO h1 => by
    refine hut O hO ((val_iff_lem_162 O u).2 fun a => ?_)
    have h2 := (val_iff_lem_162 O w).1 h1 a
    rw [← O.valuation_le_one_iff] at h2 ⊢
    simp only [w, map_pow] at h2
    exact (pow_le_one_iff hd.ne').1 h2
  obtain ⟨h_step_hyp_56546, h_step_hyp_16902⟩ := finrank_lt_lem_32 h_val_hyp_36 (polynomial_rings_prop_lem_504 hwt)
  have hwi : AlgebraicIndependent k w := polynomial_rings_prop_lem_846 w (h_step_hyp_56546.trans hM)
  have h_mem_hyp_3760 : ∀ a, u' a ∈ E := fun a => sum_mem fun i _ => E.toSubalgebra.smul_mem (ht i) _
  have h_step_hyp_56202 : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O u' ≤ 1 → valDef_34 O t ≤ 1 := fun O hO h1 => by
    have h2 : max 1 (valDef_34 O t) ^ d ≤ 1 := by
      rw [← core_arithmetic_eq_lem_15176 O hO]
      exact max_le le_rfl ((hu' O hO).trans (max_le le_rfl h1))
    exact (le_max_right _ _).trans ((pow_le_one_iff hd.ne').1 h2)
  obtain ⟨h_step_hyp_60570, h_step_hyp_14262⟩ := finrank_lt_lem_32 h_mem_hyp_3760 (polynomial_rings_prop_lem_504 h_step_hyp_56202)
  have h_step_hyp_40904 : AlgebraicIndependent k u' := polynomial_rings_prop_lem_846 u' (h_step_hyp_60570.trans hM)
  have h_step_hyp_8624 : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O u ≤ valDef_34 O t := fun O hO =>
    Finset.sup_le fun a _ => hc a ▸ val_sum_le_lem_16 O hO (c a) t
  have h_step_hyp_46238 : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O u' ≤ valDef_34 O t' := fun O hO =>
    Finset.sup_le fun a _ => val_sum_le_lem_16 O hO (c a) t'
  have hmono : ∀ O : ValuationSubring Ω, Monotone fun x : O.ValueGroup => x ^ d :=
    fun O a b hab => pow_le_pow_left' hab d
  have h1 := D.convex_measure_le_lem_1108 w u' hwi E h_val_hyp_36 h_mem_hyp_3760 h_step_hyp_16902 fun O hO => calc
      valDef_34 O u' ≤ max 1 (valDef_34 O t') := (h_step_hyp_46238 O hO).trans (le_max_right _ _)
      _ = max 1 (valDef_34 O t) ^ d := core_arithmetic_eq_lem_15176 O hO
      _ ≤ max 1 (valDef_34 O u) ^ d := hmono O (max_le (le_max_left _ _) (hu O hO))
      _ = max 1 (valDef_34 O w) := (polynomial_rings_eq_lem_1086 O u hd).symm
  have h2 := D.convex_measure_le_lem_1108 u' w h_step_hyp_40904 E h_mem_hyp_3760 h_val_hyp_36 h_step_hyp_14262 fun O hO => calc
      valDef_34 O w ≤ max 1 (valDef_34 O w) := le_max_right _ _
      _ = max 1 (valDef_34 O u) ^ d := polynomial_rings_eq_lem_1086 O u hd
      _ ≤ max 1 (valDef_34 O t) ^ d := hmono O (max_le_max le_rfl (h_step_hyp_8624 O hO))
      _ = max 1 (valDef_34 O t') := (core_arithmetic_eq_lem_15176 O hO).symm
      _ ≤ max 1 (valDef_34 O u') := max_le (le_max_left _ _) (hu' O hO)
  have hwu : adjoin k (Set.range w) ≤ adjoin k (Set.range u) :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => pow_mem (subset_adjoin k (Set.range u) ⟨a, rfl⟩) d)
  have h_mem_hyp_3470 : adjoin k (Set.range u) ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 h_mem_hyp_1296)
  have h_step_hyp_27072 : adjoin k (Set.range u') ≤ adjoin k (Set.range t') :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => sum_mem fun i _ =>
      (adjoin k (Set.range t')).toSubalgebra.smul_mem (subset_adjoin k (Set.range t') ⟨i, rfl⟩) _)
  have h_step_hyp_15538 : adjoin k (Set.range t') ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 ht)
  have artinGaloisDef_1372 := relfinrank_mul_relfinrank hwu h_mem_hyp_3470
  have artin_galois_exists_of_det_lem_2 := relfinrank_mul_relfinrank h_step_hyp_27072 h_step_hyp_15538
  have hiso : (adjoin k (Set.range u')).relfinrank (adjoin k (Set.range t')) =
      (adjoin k (Set.range u)).relfinrank E := by
    have e1 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j
    have e2 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j'
    simp only [adjoin_map, ← Set.range_comp, hj, h_step_hyp_53842, hj', h_step_hyp_53740] at e1 e2
    rw [e1, e2]
  rw [D.finrank_eq_lem_260 u hui hd] at artinGaloisDef_1372
  rw [hiso] at artin_galois_exists_of_det_lem_2
  apply Nat.eq_of_mul_eq_mul_left h_step_hyp_32518
  rw [artin_galois_exists_of_det_lem_2, ← le_antisymm h2 h1, ← artinGaloisDef_1372, mul_comm]
end val

theorem polynomial_rings_eq_lem_6172 [Algebra Ω K] [IsScalarTower k Ω K] {t : Fin 2 → K} (ht : AlgebraicIndependent Ω t) (y : σ → Ω) (q : τ → Ω) :
    polyIdealPrimeDef k (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) = mvpolyPolyIdealDef_114 k y q := by
  ext P
  let φ : MvPolynomial (Fin 2) Ω →ₐ[k] K := (MvPolynomial.aeval t).restrictScalars k
  have hφ : ∀ x, φ x = MvPolynomial.aeval t x := fun _ => rfl
  have hcomp : aeval (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) P =
      φ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => aeval g P) (funext fun s => ?_)
    rcases s with i | j
    · simp [hφ, mul_comm]
    · simp [hφ, mul_comm]
  simp only [polyIdealPrimeDef, mvpolyPolyIdealDef_114, RingHom.mem_ker, hcomp, hφ]
  exact map_eq_zero_iff _ ht
theorem polynomial_rings_eq_lem_2944 (y : σ → Ω) (q : τ → Ω) {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : mvpolyPolyIdealDef_114 k (a • y) (b • q) = mvpolyPolyIdealDef_114 k y q := by
  set c : Fin 2 → Ω := ![a, b] with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => by fin_cases i <;> simp [hc, ha, hb]
  let ψ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i) * X i
  let ψ' : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i)⁻¹ * X i
  have hinv : ψ'.comp ψ = AlgHom.id Ω _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc0 i), C_1, one_mul]
  have hinj : Function.Injective ψ := by
    intro P P' h
    have := congrArg ψ' h
    simpa [← AlgHom.comp_apply, hinv] using this
  have hcomp : ∀ P : MvPolynomial (σ ⊕ τ) k,
      aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) P =
        ψ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    intro P
    have : (aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) :
          MvPolynomial (σ ⊕ τ) k →ₐ[k] MvPolynomial (Fin 2) Ω) =
        (ψ.restrictScalars k).comp (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1))) := by
      apply MvPolynomial.algHom_ext
      rintro (i | j) <;>
        simp [ψ, hc, Pi.smul_apply, smul_eq_mul, C_mul, mul_comm, mul_left_comm, mul_assoc]
    exact congrArg (fun f => f P) this
  ext P
  simp only [mvpolyPolyIdealDef_114, RingHom.mem_ker, hcomp]
  exact map_eq_zero_iff ψ hinj
theorem mvpoly_poly_eq_lem_1174 (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) (P : MvPolynomial (σ ⊕ τ) k) :
    aeval (Sum.elim (fun i => MvPolynomial.C ((j ∘ y) i) * X 0) (fun l => MvPolynomial.C ((j ∘ q) l) * X 1) :
        σ ⊕ τ → MvPolynomial (Fin 2) K) P =
      MvPolynomial.map (j : Ω →+* K)
        (aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun l => MvPolynomial.C (q l) * X 1) :
          σ ⊕ τ → MvPolynomial (Fin 2) Ω) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]
    cases i <;> simp

theorem mvpoly_poly_le_lem_328 (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) : mvpolyPolyIdealDef_114 k (j ∘ y) (j ∘ q) = mvpolyPolyIdealDef_114 k y q := by
  ext P
  simp only [mvpolyPolyIdealDef_114, RingHom.mem_ker]
  rw [mvpoly_poly_eq_lem_1174 j y q P]
  exact map_eq_zero_iff _ (MvPolynomial.map_injective _ (j : Ω →+* K).injective)
theorem polynomial_rings_prop_lem_638 {L υ : Type} [Field L] [Algebra k L] [Algebra Ω L]
    [IsScalarTower k Ω L] {u : υ → L} (hu : AlgebraicIndependent Ω u) (E : IntermediateField k L)
    (hE : E.toSubalgebra ≤ (IsScalarTower.toAlgHom k Ω L).range) : AlgebraicIndependent E u := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k Ω L) (algebraMap Ω L).injective
  let ψ : E →+* Ω := e.symm.toRingHom.comp (Subalgebra.inclusion hE).toRingHom
  let _ : Algebra E Ω := ψ.toAlgebra
  have _ : IsScalarTower E Ω L := IsScalarTower.of_algebraMap_eq fun x => by
    have h : (e (e.symm (Subalgebra.inclusion hE x)) : L) =
        algebraMap Ω L (e.symm (Subalgebra.inclusion hE x)) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  exact hu.restrictScalars ψ.injective

theorem polynomial_rings_eq_lem_7092 {F L υ : Type} [Field F] [Field L] [Algebra F L] {u : υ → L}
    (hu : AlgebraicIndependent F u) : mvpoly_poly_eq_lem_4 F (Set.range u) = Cardinal.mk υ := by
  rw [D.card_exists_lem_116, show polyIdealPrimeDef F u = ⊥ from (RingHom.injective_iff_ker_eq_bot _).mp hu,
    (AlgEquiv.quotientBot F (MvPolynomial υ F)).trdeg_eq, MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id]

theorem mvpoly_poly_eq_lem_136 {y : σ → Ω} {q : τ → Ω} {i₀ : σ} {j₀ : τ} (hy : y i₀ = 1)
    (hq : q j₀ = 1) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ mvpolyPolyIdealDef_114 k y q) = mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem q) + 2 := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := polynomial_rings_exists_lem_518 k Ω
  rw [← polynomial_rings_eq_lem_6172 ht y q, ← D.card_exists_lem_116]
  set f := IsScalarTower.toAlgHom k Ω L with hf
  set z := Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q)) with hz
  set A := f '' (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem q) with hA
  have h0 : t 0 ≠ 0 := ht.ne_zero 0
  have h1 : t 1 ≠ 0 := ht.ne_zero 1
  have hgen : adjoin k (Set.range z) = adjoin k (A ∪ Set.range t) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨i | j, rfl⟩
      · have hA' : f (y i) ∈ A := ⟨y i, Or.inl ⟨i, i₀, by rw [hy, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inl, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
      · have hA' : f (q j) ∈ A := ⟨q j, Or.inr ⟨j, j₀, by rw [hq, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inr, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨1, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
    · rw [adjoin_le_iff]
      rintro _ (⟨a, ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩, rfl⟩ | ⟨m, rfl⟩)
      · have he : f (y i / y j) = z (Sum.inl i) / z (Sum.inl j) := by
          simp [z, f, mul_div_mul_left _ _ h0]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · have he : f (q i / q j) = z (Sum.inr i) / z (Sum.inr j) := by
          simp [z, f, mul_div_mul_left _ _ h1]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · fin_cases m
        · exact subset_adjoin _ _ ⟨Sum.inl i₀, by simp [z, hy]⟩
        · exact subset_adjoin _ _ ⟨Sum.inr j₀, by simp [z, hq]⟩
  have hE : (adjoin k A).toSubalgebra ≤ f.range := by
    rw [← AlgHom.fieldRange_toSubalgebra, toSubalgebra_le_toSubalgebra, adjoin_le_iff]
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  calc mvpoly_poly_eq_lem_4 k (Set.range z) = mvpoly_poly_eq_lem_4 k (A ∪ Set.range t) := by rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, hgen]
    _ = mvpoly_poly_eq_lem_4 k A + mvpoly_poly_eq_lem_4 (adjoin k A) (Set.range t) := polynomial_rings_eq_lem_4960 _ _
    _ = mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem q) + 2 := by
      rw [hA, matrix_linear_eq_lem_1612, polynomial_rings_eq_lem_7092 (polynomial_rings_prop_lem_638                             ht _ hE)]
      simp

theorem mvpoly_poly_eq_lem_2396 {y : σ → Ω} {q : τ → Ω} (hy : y ≠ 0) (hq : q ≠ 0) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ mvpolyPolyIdealDef_114 k y q) = mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem q) + 2 := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.mp hy
  obtain ⟨j₀, hj⟩ := Function.ne_iff.mp hq
  have hi' : y i₀ ≠ 0 := hi
  have hj' : q j₀ ≠ 0 := hj
  have ha : (y i₀)⁻¹ ≠ 0 := inv_ne_zero hi'
  have hb : (q j₀)⁻¹ ≠ 0 := inv_ne_zero hj'
  rw [← polynomial_rings_eq_lem_2944 y q ha hb, ← convex_measure_prop_of_zmod_lem_308 y ha, ← convex_measure_prop_of_zmod_lem_308 q hb]
  exact mvpoly_poly_eq_lem_136 (i₀ := i₀) (j₀ := j₀) (by simp [inv_mul_cancel₀ hi'])
    (by simp [inv_mul_cancel₀ hj'])

def IsPolynomialRingsIffPred44 (S : WittSubspaceNs1120 k) (y : S.ι → Ω) : Prop := ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → (P ∈ S.I ↔ aeval y P = 0)
theorem polynomial_rings_eq_lem_4534 (y : σ → Ω) (q : τ → Ω) :
    (mvpolyPolyIdealDef_114 k y q).comap (rename Sum.swap) = mvpolyPolyIdealDef_114 k q y := by
  set e : MvPolynomial (Fin 2) Ω →ₐ[k] MvPolynomial (Fin 2) Ω :=
    (rename (Equiv.swap (0 : Fin 2) 1)).restrictScalars k with he
  have hinj : Function.Injective e := rename_injective _ (Equiv.injective _)
  ext P
  simp only [Ideal.mem_comap, mvpolyPolyIdealDef_114, RingHom.mem_ker]
  rw [aeval_rename]
  have hcomp : aeval ((Sum.elim (fun i => MvPolynomial.C (y i) * X 0)
      (fun j => MvPolynomial.C (q j) * X 1)) ∘ Sum.swap) P =
      e (aeval (Sum.elim (fun j => MvPolynomial.C (q j) * X 0)
        (fun i => MvPolynomial.C (y i) * X 1)) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext s
    rcases s with j | i <;> simp [he]
  rw [hcomp, map_eq_zero_iff _ hinj]

theorem ideal_eq_lem_274 (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : IsPolynomialRingsIffPred44 S y) (q : τ → Ω) : (mvpolyPolyIdealDef_114 k y q).comap (rename Sum.inl) = S.I := by
  rw [← polynomial_rings_eq_lem_3034 S hy q, ← polynomial_rings_eq_lem_4534 y q]
  ext P
  simp only [Ideal.mem_comap, rename_rename]
  rfl
theorem mvpoly_poly_mem_lem_284 (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : IsPolynomialRingsIffPred44 S y) {z : S.ι → K} (h : IsMatrixLinearLePred62 k y z) : S.ArtinGaloisNs2186 z := by
  intro P hP
  rw [polyIdealPrimeDef, RingHom.mem_ker]
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm : homogeneousComponent m P ∈ S.I := S.hom P hP m
  exact h m _ (homogeneousComponent_isHomogeneous m P) ((hy m _ (homogeneousComponent_isHomogeneous m P)).1 hm)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_472 {P : MvPolynomial σ k} {d : ℕ} (hP : P.IsHomogeneous d) (c : Ω) (y : σ → Ω) :
    aeval (c • y) P = c ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ i ∈ m.support, m i = d := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm']
  ring

theorem artin_galois_eq_lem_66 (S : WittSubspaceNs1120 k) (c : Ω) (y : S.ι → Ω) : S.matrix_linear_exists_lem_20 (c • y) = c ^ S.d • S.matrix_linear_exists_lem_20 y := by
  funext i
  simp only [ArtinGaloisNs1976.matrix_linear_exists_lem_20, Pi.smul_apply, smul_eq_mul]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_472 (S.artin_galois_eq_lem_1890 i) c y
theorem core_arithmetic_eq_lem_4674 (S : WittSubspaceNs1120 k) (j : Ω →ₐ[k] K) (y : S.ι → Ω) : S.matrix_linear_exists_lem_20 (j ∘ y) = j ∘ S.matrix_linear_exists_lem_20 y := by
  funext i
  change aeval (fun s => j (y s)) (S.F i) = j (aeval y (S.F i))
  rw [← AlgHom.comp_apply, comp_aeval]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_674 {R L υ : Type} [CommRing R] [CommRing L] [Algebra R L] [Fintype υ]
    {P : MvPolynomial υ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : L) (y : υ → L) :
    aeval (c • y) P = c ^ m * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw := hP (mem_support_iff.mp hα)
  have hs : ∑ i, α i = m := by
    rw [← hw]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
  ring

theorem polynomial_rings_prop_lem_1234 (S : WittSubspaceNs1120 k) {y : S.ι → K} (hy : S.ArtinGaloisNs2186 y) (c : K) : S.ArtinGaloisNs2186 (c • y) := by
  intro P hP
  rw [polyIdealPrimeDef, RingHom.mem_ker, ← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_674 (homogeneousComponent_isHomogeneous m P),
    RingHom.mem_ker.mp (hy (S.hom P hP m)), mul_zero]

theorem polynomial_rings_eq_lem_2744 [IsAlgClosed k] (S : WittSubspaceNs1120 k) {z : S.ι → Ω} (hz : S.ArtinGaloisNs2186 z) (O : ValuationSubring Ω) (hO : Over k O) :
    valDef_34 O (S.matrix_linear_exists_lem_20 z) = valDef_34 O z ^ S.d := by
  classical
  have core_arithmetic_exists_lem_828 : S.d ≠ 0 := by have := S.two_le; omega
  by_cases h_step_hyp_21172 : z = 0
  · subst h_step_hyp_21172
    have h0 : S.matrix_linear_exists_lem_20 (0 : S.ι → Ω) = 0 := by simpa [zero_pow core_arithmetic_exists_lem_828] using artin_galois_eq_lem_66 S 0 (0 : S.ι → Ω)
    have core_arithmetic_eq_lem_15176 : valDef_34 O (0 : S.ι → Ω) = 0 := by simpa using mono_val_eq_lem_2 O 0 (0 : S.ι → Ω)
    rw [h0, core_arithmetic_eq_lem_15176, zero_pow core_arithmetic_exists_lem_828]
  obtain ⟨j, hj0, hj⟩ := val_exists_lem_128 O h_step_hyp_21172
  set z' : S.ι → Ω := (z j)⁻¹ • z with hz'
  have h_mem_hyp_2126 : ∀ i, z' i ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff]
    have hle : O.valuation (z i) ≤ O.valuation (z j) := by
      rw [← hj]
      exact Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
    have hpos : 0 < O.valuation (z j) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj0)
    simp only [z', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [← div_eq_inv_mul]
    exact (div_le_one₀ hpos).mpr hle
  obtain ⟨K', iK, iA, ρ, -, h_step_hyp_32098, h_lt_hyp_894, -⟩ := ArtinGaloisNs3042.D.combinatoricsGraphDef_30 (k := k) O hO
  have h_mem_hyp_614 : ∀ i, S.matrix_linear_exists_lem_20 z' i ∈ O := fun i => (polynomial_rings_mem_of_mvpoly_poly_lem_52 hO ρ h_step_hyp_32098 h_mem_hyp_2126 (S.F i)).1
  have h1 : valDef_34 O (S.matrix_linear_exists_lem_20 z') = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h_mem_hyp_614 i)) ?_
    by_contra hlt
    replace hlt := not_le.mp hlt
    let surjDef_24 : S.ι → K' := fun i => ρ ⟨z' i, h_mem_hyp_2126 i⟩
    have happ : S.matrix_linear_exists_lem_20 surjDef_24 = 0 := by
      funext i
      obtain ⟨h, he⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_52 hO ρ h_step_hyp_32098 h_mem_hyp_2126 (S.F i)
      change aeval surjDef_24 (S.F i) = 0
      rw [← he, h_lt_hyp_894]
      exact lt_of_le_of_lt (Finset.le_sup (f := fun i => O.valuation (S.matrix_linear_exists_lem_20 z' i)) (Finset.mem_univ i)) hlt
    have hon : S.ArtinGaloisNs2186 surjDef_24 := by
      intro P hP
      obtain ⟨h, he⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_52 hO ρ h_step_hyp_32098 h_mem_hyp_2126 P
      rw [polyIdealPrimeDef, RingHom.mem_ker, ← he]
      have h0 : (⟨aeval z' P, h⟩ : O) = 0 := Subtype.ext (RingHom.mem_ker.mp (polynomial_rings_prop_lem_1234 S hz (z j)⁻¹ hP))
      rw [h0, map_zero]
    have hzb : surjDef_24 j = 1 := by
      have h_eq_hyp_8490 : (⟨z' j, h_mem_hyp_2126 j⟩ : O) = 1 := Subtype.ext (by simp [z', inv_mul_cancel₀ hj0])
      simp only [surjDef_24, h_eq_hyp_8490, map_one]
    have hinj : Function.Injective fun c : k => algebraMap k K' c • surjDef_24 := by
      intro c c' h
      have := congrFun h j
      simpa [hzb] using this
    refine (Set.infinite_range_of_injective hinj).mono ?_ (ArtinGaloisNs1976.abs_eq_lem_744 S.toArtinGaloisNs1976 1 (0 : S.ι → K'))
    rintro _ ⟨c, rfl⟩
    refine ⟨polynomial_rings_prop_lem_1234 S hon _, ?_⟩
    rw [Function.iterate_one]
    change S.matrix_linear_exists_lem_20 (algebraMap k K' c • surjDef_24) = 0
    rw [artin_galois_eq_lem_66, happ, smul_zero]
  have h_eq_hyp_7932 : z = z j • z' := by
    funext i
    simp only [z', Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hj0]
  calc valDef_34 O (S.matrix_linear_exists_lem_20 z) = valDef_34 O (S.matrix_linear_exists_lem_20 (z j • z')) := by rw [← h_eq_hyp_7932]
    _ = O.valuation (z j) ^ S.d := by rw [artin_galois_eq_lem_66, mono_val_eq_lem_2,              h1, mul_one, map_pow]
    _ = valDef_34 O z ^ S.d := by rw [hj]

section pair
variable [IsAlgClosed k] [CharZero k] (S T : WittSubspaceNs1120 k) (hd : T.d = S.d)
include hd
omit hd in
theorem finrank_le_lem_72 {F L : Type} [Field F] [Field L] [Algebra F L] {A B : IntermediateField F L}
    (h : A ≤ B) (E : IntermediateField F L) (hB : A.relfinrank B ≠ 0) :
    (A ⊔ E).relfinrank (B ⊔ E) ≤ A.relfinrank B := by
  have h_step_hyp_7626 : A ≤ A ⊔ E := le_sup_left
  have h_step_hyp_35208 : A ⊔ E ≤ B ⊔ E := sup_le_sup_right h E
  let _ : Algebra A (A ⊔ E : IntermediateField F L) := (inclusion h_step_hyp_7626).toRingHom.toAlgebra
  have : IsScalarTower A (A ⊔ E : IntermediateField F L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A (extendScalars h) := by
    rw [relfinrank_eq_finrank_of_le h] at hB
    exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hB)
  have key := adjoin_rank_le_of_isAlgebraic_right (A ⊔ E : IntermediateField F L) (extendScalars h)
  have hadj : adjoin (A ⊔ E : IntermediateField F L) ((extendScalars h : IntermediateField A L) : Set L) =
      extendScalars h_step_hyp_35208 := by
    apply restrictScalars_injective F
    rw [restrictScalars_adjoin_eq_sup, coe_extendScalars, adjoin_self, extendScalars_restrictScalars,
      sup_comm B E]
    exact le_antisymm (sup_le (sup_le (le_sup_of_le_right h) le_sup_left) le_sup_right)
      (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  rw [hadj] at key
  rw [relfinrank_eq_finrank_of_le h, relfinrank_eq_finrank_of_le h_step_hyp_35208]
  exact Cardinal.toNat_le_toNat key (Module.rank_lt_aleph0 _ _)

omit hd in
theorem polynomial_rings_eq_lem_5866 {L α β : Type} [Field L] [Fintype α] [Fintype β] (O : ValuationSubring L)
    (a : α → L) (b : β → L) : valDef_34 O (Sum.elim a b) = max (valDef_34 O a) (valDef_34 O b) := by
  unfold valDef_34
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

omit hd in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_258 {F L α : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L) {x : α → L}
    (hx : ∀ i, x i ∈ E) (P : MvPolynomial α F) : aeval x P ∈ E := by
  have hP : aeval x P ∈ Algebra.adjoin F (Set.range x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact (Algebra.adjoin_le (S := E.toSubalgebra) (by rintro _ ⟨i, rfl⟩; exact hx i)) hP

theorem finrank_eq_lem_222 {Y : S.ι → K} {Q : T.ι → K} (hY : S.GeneralPosition Y) (hQ : T.ArtinGaloisNs2186 Q) (h0 : Q ≠ 0)
    (hs : polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 Y) (T.matrix_linear_exists_lem_20 Q)) = polyIdealPrimeDef k (Sum.elim Y Q)) (hr : linear_recurrence_le_lem Q ⊆ adjoin k (linear_recurrence_le_lem Y ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 Q)))
    (hn : (S.n : Cardinal) + 1 ≤ mvpoly_poly_eq_lem_4 k (Set.range (Sum.elim Y Q))) : mvpoly_poly_eq_lem_4 k (Set.range (Sum.elim Y Q)) = S.n + 1 ∧
      (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y) ⊔ T.polynomialRingsDef_528 (T.matrix_linear_exists_lem_20 Q)).relfinrank (S.polynomialRingsDef_528 Y ⊔ T.polynomialRingsDef_528 (T.matrix_linear_exists_lem_20 Q)) = S.d ^ S.n := by
  classical
  have core_arithmetic_exists_lem_828 : 0 < S.d := by have := S.two_le; omega
  have h_step_hyp_14254 : S.ArtinGaloisNs2186 Y := hY.ge
  obtain ⟨M, hM⟩ := polynomial_rings_eq_lem_2812 (k := k) (Set.finite_range (Sum.elim Y Q))
  have core_arithmetic_eq_lem_15176 : ∀ O : ValuationSubring K, Over k O →
      max 1 (valDef_34 O (Sum.elim (S.matrix_linear_exists_lem_20 Y) (T.matrix_linear_exists_lem_20 Q))) = max 1 (valDef_34 O (Sum.elim Y Q)) ^ S.d := by
    intro O hO
    rw [polynomial_rings_eq_lem_5866, polynomial_rings_eq_lem_5866, polynomial_rings_eq_lem_2744 S h_step_hyp_14254 O hO, polynomial_rings_eq_lem_2744 T hQ O hO, hd]
    have hmono : Monotone (fun x : O.ValueGroup => x ^ S.d) := fun a b h => pow_le_pow_left' h _
    generalize valDef_34 O Y = a
    generalize valDef_34 O Q = b
    rw [show max 1 (max a b) ^ S.d = max (1 ^ S.d) (max a b ^ S.d) from hmono.map_max,
      show max a b ^ S.d = max (a ^ S.d) (b ^ S.d) from hmono.map_max, one_pow]
  have ht : ∀ i, Sum.elim (S.matrix_linear_exists_lem_20 Y) (T.matrix_linear_exists_lem_20 Q) i ∈ adjoin k (Set.range (Sum.elim Y Q)) := by
    rintro (i | i)
    · exact polynomial_rings_mem_of_mvpoly_poly_lem_258 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inl l, rfl⟩) _
    · exact polynomial_rings_mem_of_mvpoly_poly_lem_258 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have IsPolyCoeffNatDegLePred6 := finrank_eq_lem_76 (Sum.elim Y Q) (Sum.elim (S.matrix_linear_exists_lem_20 Y) (T.matrix_linear_exists_lem_20 Q)) hs ht core_arithmetic_exists_lem_828 hM core_arithmetic_eq_lem_15176
  rw [Set.Sum.elim_range, adjoin_union] at IsPolyCoeffNatDegLePred6
  set A := S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y) ⊔ T.polynomialRingsDef_528 (T.matrix_linear_exists_lem_20 Q)
  set E := S.polynomialRingsDef_528 Y ⊔ T.polynomialRingsDef_528 (T.matrix_linear_exists_lem_20 Q)
  set C := adjoin k (Set.range (Sum.elim Y Q))
  have h_step_hyp_46402 : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y) ≤ S.polynomialRingsDef_528 Y :=
    adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact polynomial_rings_mem_of_mvpoly_poly_lem_258 _ (fun l => subset_adjoin k (Set.range Y) ⟨l, rfl⟩) _)
  have h_step_hyp_7626 : A ≤ E := sup_le_sup_right h_step_hyp_46402 _
  have h_step_hyp_22614 : E ≤ C := by
    refine sup_le (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨Sum.inl i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact polynomial_rings_mem_of_mvpoly_poly_lem_258 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have hmul := relfinrank_mul_relfinrank h_step_hyp_7626 h_step_hyp_22614
  change A.relfinrank C = S.d ^ M at IsPolyCoeffNatDegLePred6
  have happ := S.finrank_eq_lem_274 hY
  have hb : A.relfinrank E ≤ S.d ^ S.n :=
    (finrank_le_lem_72 h_step_hyp_46402 _ (by rw [happ]; positivity)).trans_eq happ
  obtain ⟨j, hj⟩ : ∃ j, Q j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext hc)
  obtain ⟨i, hi⟩ : ∃ i, T.matrix_linear_exists_lem_20 Q i ≠ 0 := by
    by_contra hc
    push Not at hc
    have hX : (X (Sum.inr j) : MvPolynomial (S.ι ⊕ T.ι) k) ∈ polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 Y) (T.matrix_linear_exists_lem_20 Q)) := by
      simp [polyIdealPrimeDef, RingHom.mem_ker, hc]
    rw [hs] at hX
    exact hj (by simpa [polyIdealPrimeDef, RingHom.mem_ker] using hX)
  have hsub : linear_recurrence_le_lem Y ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 Q) ⊆ (E : Set K) := by
    rintro _ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact div_mem (le_sup_left (b := T.polynomialRingsDef_528 (T.matrix_linear_exists_lem_20 Q)) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_left (b := T.polynomialRingsDef_528 (T.matrix_linear_exists_lem_20 Q)) (subset_adjoin k _ ⟨b, rfl⟩))
    · exact div_mem (le_sup_right (a := S.polynomialRingsDef_528 Y) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_right (a := S.polynomialRingsDef_528 Y) (subset_adjoin k _ ⟨b, rfl⟩))
  have log_height_finrank_le_lem_62 : ∀ a ∈ linear_recurrence_le_lem Q, a ∈ E := fun a ha => adjoin_le_iff.mpr hsub (hr ha)
  have hu : ∀ l, ((Q j)⁻¹ • Q) l ∈ E := fun l => log_height_finrank_le_lem_62 _ ⟨l, j, by simp [div_eq_mul_inv, mul_comm]⟩
  have h_step_hyp_42156 : Q = Q j • ((Q j)⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ hj, one_smul]
  have h_step_hyp_266 : T.matrix_linear_exists_lem_20 Q i = Q j ^ S.d * T.matrix_linear_exists_lem_20 ((Q j)⁻¹ • Q) i := by
    conv_lhs => rw [h_step_hyp_42156, artin_galois_eq_lem_66]
    rw [hd]
    rfl
  have deriv_coeff_nat_deg_le_lem_6 : Q j ^ S.d ∈ E := by
    have coeff_ne_zero_of_val_lem : T.matrix_linear_exists_lem_20 ((Q j)⁻¹ • Q) i ≠ 0 := fun h => hi (by rw [h_step_hyp_266, h, mul_zero])
    rw [show Q j ^ S.d = T.matrix_linear_exists_lem_20 Q i / T.matrix_linear_exists_lem_20 ((Q j)⁻¹ • Q) i by rw [h_step_hyp_266, mul_div_assoc, div_self coeff_ne_zero_of_val_lem, mul_one]]
    exact div_mem (le_sup_right (a := S.polynomialRingsDef_528 Y) (subset_adjoin k _ ⟨i, rfl⟩)) (polynomial_rings_mem_of_mvpoly_poly_lem_258 E hu _)
  have hint : IsIntegral E (Q j) :=
    ⟨Polynomial.X ^ S.d - Polynomial.C ⟨_, deriv_coeff_nat_deg_le_lem_6⟩, Polynomial.monic_X_pow_sub_C _ core_arithmetic_exists_lem_828.ne', by simp⟩
  have := adjoin.finiteDimensional hint
  have h_le_hyp_9172 : extendScalars h_step_hyp_22614 ≤ E⟮Q j⟯ := by
    intro x hx
    change x ∈ (E⟮Q j⟯).restrictScalars k
    rw [restrictScalars_adjoin_eq_sup]
    refine (adjoin_le_iff.mpr ?_ : C ≤ E ⊔ adjoin k {Q j}) hx
    rintro _ ⟨l | l, rfl⟩
    · exact le_sup_left (b := adjoin k {Q j}) (le_sup_left (b := T.polynomialRingsDef_528 (T.matrix_linear_exists_lem_20 Q)) (subset_adjoin k _ ⟨l, rfl⟩))
    · have hl : Q l = Q l / Q j * Q j := by field_simp
      change Q l ∈ E ⊔ adjoin k {Q j}
      rw [hl]
      exact mul_mem (le_sup_left (b := adjoin k {Q j}) (log_height_finrank_le_lem_62 _ ⟨l, j, rfl⟩))
        (le_sup_right (a := E) (mem_adjoin_simple_self k (Q j)))
  have ha : E.relfinrank C ≤ S.d := by
    rw [relfinrank_eq_finrank_of_le h_step_hyp_22614]
    refine (IntermediateField.finrank_le_of_le_right h_le_hyp_9172).trans ?_
    rw [adjoin.finrank hint]
    refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (Q j)
      (Polynomial.X_pow_sub_C_ne_zero core_arithmetic_exists_lem_828 (⟨_, deriv_coeff_nat_deg_le_lem_6⟩ : E)) (by simp))).trans ?_
    rw [Polynomial.natDegree_X_pow_sub_C]
  rw [hM] at hn
  norm_cast at hn
  have hM' : M = S.n + 1 := by
    have hle : S.d ^ M ≤ S.d ^ (S.n + 1) := by
      rw [← IsPolyCoeffNatDegLePred6, ← hmul, pow_succ]
      exact Nat.mul_le_mul hb ha
    have := (Nat.pow_le_pow_iff_right S.two_le).mp hle
    omega
  refine ⟨by rw [hM, hM']; push_cast; rfl, le_antisymm hb ?_⟩
  have IsSumExistsPred28 : S.d ^ S.n * S.d ≤ A.relfinrank E * S.d := by
    rw [← pow_succ, ← hM', ← IsPolyCoeffNatDegLePred6, ← hmul]
    exact Nat.mul_le_mul_left _ ha
  exact Nat.le_of_mul_le_mul_right IsSumExistsPred28 core_arithmetic_exists_lem_828
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_le_lem_286 (Y : S.ι → K) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y) ≤ S.polynomialRingsDef_528 Y := by
  rw [ArtinGaloisNs1976.polynomialRingsDef_528, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k _ ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

omit hd [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_eq_zero_lem_296 (φ : K →ₐ[k] K) {Y : S.ι → K} (hY : S.ArtinGaloisNs2186 Y) : S.ArtinGaloisNs2186 (φ ∘ Y) := by
  intro P hP
  have hP' : aeval Y P = 0 := hY hP
  change aeval (fun i => φ (Y i)) P = 0
  rw [← comp_aeval_apply, hP', map_zero]

omit hd [IsAlgClosed k] [CharZero k] in
theorem finrank_exists_lem_46 (φ : K →ₐ[k] K) (Y : S.ι → K) : S.matrix_linear_exists_lem_20 (φ ∘ Y) = φ ∘ S.matrix_linear_exists_lem_20 Y := by
  funext i
  exact (comp_aeval_apply Y φ (S.F i)).symm

omit hd in
theorem polynomial_rings_mem_of_finrank_lem [IsAlgClosed K] {Y Y' : S.ι → K} (hY : S.ArtinGaloisNs2186 Y) (E : IntermediateField k K)
    (h : (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y) ⊔ E).relfinrank (S.polynomialRingsDef_528 Y ⊔ E) = S.d ^ S.n) (hY' : S.ArtinGaloisNs2186 Y') (he : S.matrix_linear_exists_lem_20 Y' = S.matrix_linear_exists_lem_20 Y) :
    ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ ∀ a ∈ E, φ a = a := by
  classical
  set L := S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y) ⊔ E with hL
  have hle : L ≤ S.polynomialRingsDef_528 Y ⊔ E := sup_le_sup_right (polynomial_rings_le_lem_286 S Y) E
  have hadj : adjoin L (Set.range Y) = extendScalars hle := by
    apply restrictScalars_injective k
    rw [restrictScalars_adjoin_eq_sup, extendScalars_restrictScalars, hL]
    change S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y) ⊔ E ⊔ S.polynomialRingsDef_528 Y = S.polynomialRingsDef_528 Y ⊔ E
    rw [sup_right_comm, sup_eq_right.2 (polynomial_rings_le_lem_286 S Y)]
  have hfin : Module.finrank L (adjoin L (Set.range Y)) = S.d ^ S.n := by
    rw [hadj, ← relfinrank_eq_finrank_of_le]
    exact h
  have hpos : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have : FiniteDimensional L (adjoin L (Set.range Y)) := FiniteDimensional.of_finrank_pos (hfin ▸ hpos)
  have hsep : ∀ i, IsSeparable L (Y i) := fun i => by
    have hi : IsIntegral L (Y i) :=
      (isIntegral_iff (x := (⟨Y i, subset_adjoin L _ ⟨i, rfl⟩⟩ : adjoin L (Set.range Y)))).1 (.of_finite L _)
    exact (minpoly.irreducible hi).separable
  have hcard := ArtinGaloisNs3042.D.finrank_ncard_abs_eq_lem (k := L) Y hsep
  rw [hfin] at hcard
  have hsub : {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} ⊆ {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[1] y = S.matrix_linear_exists_lem_20 Y} := by
    rintro _ ⟨τ, rfl⟩
    refine ⟨polynomial_rings_eq_zero_lem_296 S ((τ : K →ₐ[L] K).restrictScalars k) hY, ?_⟩
    rw [Function.iterate_one]
    refine (finrank_exists_lem_46 S ((τ : K →ₐ[L] K).restrictScalars k) Y).trans ?_
    funext i
    exact τ.commutes ⟨S.matrix_linear_exists_lem_20 Y i, le_sup_left (b := E) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard]; simpa using S.ncard_abs_le_lem_64 1 (S.matrix_linear_exists_lem_20 Y)) (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 Y))
  obtain ⟨τ, hτ⟩ : Y' ∈ {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} := heq ▸ ⟨hY', by simpa using he⟩
  exact ⟨τ.restrictScalars k, hτ.symm, fun a ha => τ.commutes ⟨a, le_sup_right (a := S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 Y)) ha⟩⟩
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_exists_of_poly_lem_2 [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω) {p : Polynomial O}
    (hp : p.Monic) {c : Ω} (hc : (p.map ξ).IsRoot c) : ∃ b, ξ b = c := by
  induction h : p.natDegree generalizing p with
  | zero =>
    obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hp h
    simp at hc
  | succ n ih =>
    have IsPolyCoeffNatDegLePred6 : (p.map (algebraMap O K)).natDegree = n + 1 := by
      rw [Polynomial.Monic.natDegree_map hp, h]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algebraMap O K)) fun h0 => by
      rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le] at IsPolyCoeffNatDegLePred6
      omega
    have h_mem_hyp_3644 : IsIntegral O r := ⟨p, hp, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr⟩
    obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_mem_hyp_3644
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : p.IsRoot r' := by
      apply Subtype.val_injective
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hr
      simpa using hr
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr witt_subspace_prop_of_mvpoly_poly_lem_138
    have hm : (p /ₘ (Polynomial.X - Polynomial.C r')).Monic :=
      (Polynomial.monic_X_sub_C r').of_mul_monic_left (hfac.symm ▸ hp)
    have hn : (p /ₘ (Polynomial.X - Polynomial.C r')).natDegree = n := by
      have := congrArg Polynomial.natDegree hfac
      rw [(Polynomial.monic_X_sub_C r').natDegree_mul hm, Polynomial.natDegree_X_sub_C, h] at this
      omega
    rw [← hfac, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hc
    rcases hc with hc | hc
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hc
      exact ⟨r', hc.symm⟩
    · exact ih hm hc hn

omit [IsAlgClosed k] [CharZero k] [Algebra k K] hd in
theorem polynomial_rings_mem_lem_38 [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω)
    {A : Subalgebra k Ω} (hA : ∀ a ∈ A, a ∈ ξ.range) {c : Ω} (hc : IsIntegral A c) : c ∈ ξ.range := by
  obtain ⟨p, hp, hpc⟩ := hc
  have hl : p.map (algebraMap A Ω) ∈ Polynomial.lifts ξ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact RingHom.mem_range.mp (hA _ (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
  obtain ⟨b, hb⟩ := polynomial_rings_exists_of_poly_lem_2 ξ hqm (c := c) (by
    rw [hq, Polynomial.IsRoot, Polynomial.eval_map]
    exact hpc)
  exact ⟨b, hb⟩

omit [IsAlgClosed k] [CharZero k] hd in
theorem polynomial_rings_mem_lem_374 {O : ValuationSubring K} {A : Subalgebra k K} (hA : ∀ a ∈ A, a ∈ O) {c : K}
    (hc : IsIntegral A c) : c ∈ O := by
  obtain ⟨p, hp, hpc⟩ := hc
  let f : A →+* O := (algebraMap A K).codRestrict O fun a => hA _ a.2
  have hint : IsIntegral O c := ⟨p.map f, hp.map f, by
    rw [Polynomial.eval₂_map]
    exact hpc⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact b.2

omit hd in
theorem polynomial_rings_exists_lem_174 [IsAlgClosed K] [IsAlgClosed Ω] {Y : S.ι → K} {Q : T.ι → K} (hY : S.GeneralPosition Y) (hQ : T.ArtinGaloisNs2186 Q)
    (ht : ∀ Y', S.ArtinGaloisNs2186 Y' → S.matrix_linear_exists_lem_20 Y' = S.matrix_linear_exists_lem_20 Y → ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ φ ∘ T.matrix_linear_exists_lem_20 Q = T.matrix_linear_exists_lem_20 Q)
    {y : S.ι → Ω} {q : T.ι → Ω} (hy : S.ArtinGaloisNs2186 y) (h : polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 Y) (T.matrix_linear_exists_lem_20 Q)) ≤ polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 y) q)) :
    ∃ q', polyIdealPrimeDef k (Sum.elim Y Q) ≤ polyIdealPrimeDef k (Sum.elim y q') ∧ T.matrix_linear_exists_lem_20 q' = q := by
  classical
  obtain ⟨O, hO, hx, ξ, h_step_hyp_35494, h_eq_hyp_742, h_ne_zero_hyp_416⟩ := norm_iff_lem (Ω := K) (K := Ω) h
  have h_step_hyp_46402 : ∀ i, S.matrix_linear_exists_lem_20 Y i ∈ O := fun i => hx (Sum.inl i)
  have h_le_hyp_3070 : ∀ j, T.matrix_linear_exists_lem_20 Q j ∈ O := fun j => hx (Sum.inr j)
  have h_step_hyp_22538 : ∀ i, ξ ⟨_, h_step_hyp_46402 i⟩ = S.matrix_linear_exists_lem_20 y i := fun i => h_eq_hyp_742 (Sum.inl i)
  have h_step_hyp_38114 : ∀ j, ξ ⟨_, h_le_hyp_3070 j⟩ = q j := fun j => h_eq_hyp_742 (Sum.inr j)
  have hcong : ∀ a b : O, ξ a = ξ b → O.valuation ((a : K) - b) < 1 := fun a b hab =>
    (h_ne_zero_hyp_416 (a - b)).mp (by rw [map_sub, hab, sub_self])
  have h_step_hyp_15488 : ∀ a b : O, O.valuation ((a : K) - b) < 1 → ξ a = ξ b := fun a b hab =>
    sub_eq_zero.mp (by rw [← map_sub]; exact (h_ne_zero_hyp_416 (a - b)).mpr hab)
  have hyr : ∀ i, y i ∈ ξ.range := fun i => by
    refine polynomial_rings_mem_lem_38 ξ (fun a ha => ?_) (S.polynomial_rings_eq_lem_5718 hy i)
    refine Algebra.adjoin_le (S := { ξ.range with
      algebraMap_mem' := fun c => ⟨⟨_, hO c⟩, h_step_hyp_35494 c⟩ }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact ⟨_, h_step_hyp_22538 j⟩
  choose z hz using fun i => RingHom.mem_range.mp (hyr i)
  obtain ⟨Y', h_step_hyp_45548, h_step_hyp_49624, h_step_hyp_816⟩ := S.val_exists_lem_166 1 ((S.polynomial_rings_iff_lem_516 hY.ge).mpr hY) O hO (fun i => (z i : K))
    (fun i => (z i).2) (fun P hP => by
      obtain ⟨hm, he⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_52 hO ξ h_step_hyp_35494 (fun i => (z i).2) P
      refine (h_ne_zero_hyp_416 ⟨_, hm⟩).mp ?_
      rw [he]
      simp only [Subtype.coe_eta, hz]
      exact RingHom.mem_ker.mp (hy hP))
    (fun i => by
      obtain ⟨hm, he⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_52 hO ξ h_step_hyp_35494 (fun i => (z i).2) (S.F i)
      refine hcong ⟨_, hm⟩ ⟨_, h_step_hyp_46402 i⟩ ?_
      rw [he, h_step_hyp_22538]
      simp only [Subtype.coe_eta, hz]
      rfl)
  rw [Function.iterate_one] at h_step_hyp_49624
  have h_mem_hyp_558 : ∀ i, Y' i ∈ O := fun i => by
    have := O.add_mem _ _ (O.mem_of_valuation_le_one _ (h_step_hyp_816 i).le) (z i).2
    rwa [sub_add_cancel] at this
  have h_step_hyp_4074 : ∀ i, ξ ⟨_, h_mem_hyp_558 i⟩ = y i := fun i => by
    rw [← hz i]
    exact h_step_hyp_15488 _ _ (h_step_hyp_816 i)
  obtain ⟨φ, h_step_hyp_8018, h_step_hyp_62598⟩ := ht Y' h_step_hyp_45548 h_step_hyp_49624
  have h_step_hyp_28786 : T.ArtinGaloisNs2186 (φ ∘ Q) := by
    intro P hP
    show aeval (fun j => (φ : K →ₐ[k] K) (Q j)) P = 0
    rw [← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp (hQ hP), map_zero]
  have h_step_hyp_20538 : T.matrix_linear_exists_lem_20 (φ ∘ Q) = T.matrix_linear_exists_lem_20 Q := by
    have := core_arithmetic_eq_lem_4674 T (φ : K →ₐ[k] K) Q
    rw [AlgEquiv.coe_toAlgHom] at this
    rw [this, h_step_hyp_62598]
  have h_step_hyp_22802 : ∀ j, φ (Q j) ∈ O := fun j => by
    have hi := T.polynomial_rings_eq_lem_5718 h_step_hyp_28786 j
    rw [h_step_hyp_20538] at hi
    refine polynomial_rings_mem_lem_374 (fun a ha => ?_) hi
    refine Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := hO }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact h_le_hyp_3070 j
  refine ⟨fun j => ξ ⟨_, h_step_hyp_22802 j⟩, fun P hP => ?_, funext fun j => ?_⟩
  · have hx' : ∀ s, Sum.elim Y' (φ ∘ Q) s ∈ O := fun s => by
      cases s with
      | inl i => exact h_mem_hyp_558 i
      | inr j => exact h_step_hyp_22802 j
    obtain ⟨hm, he⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_52 hO ξ h_step_hyp_35494 hx' P
    have h_eq_hyp_9734 : (fun s => ξ ⟨Sum.elim Y' (φ ∘ Q) s, hx' s⟩) = Sum.elim y fun j => ξ ⟨_, h_step_hyp_22802 j⟩ := by
      funext s
      cases s with
      | inl i => exact h_step_hyp_4074 i
      | inr j => rfl
    have h0 : aeval (Sum.elim Y' (φ ∘ Q)) P = 0 := by
      have e : Sum.elim Y' (φ ∘ Q) = fun s => (φ : K →ₐ[k] K) (Sum.elim Y Q s) := by
        rw [← h_step_hyp_8018]
        funext s
        cases s <;> rfl
      rw [e, ← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp hP, map_zero]
    show aeval _ P = 0
    rw [← h_eq_hyp_9734, ← he, show (⟨_, hm⟩ : O) = 0 from Subtype.ext h0, map_zero]
  · obtain ⟨hm, he⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_52 hO ξ h_step_hyp_35494 (x := fun j => φ (Q j)) h_step_hyp_22802 (T.F j)
    show aeval _ (T.F j) = q j
    rw [← he, ← h_step_hyp_38114 j]
    exact congrArg ξ (Subtype.ext (congrFun h_step_hyp_20538 j))
omit [IsAlgClosed k] [CharZero k] hd in
theorem polynomial_rings_eq_lem_2844 [Algebra Ω K] {t : ι → K} (ht : AlgebraicIndependent Ω t) {n : ℕ}
    (hn : 0 < n) : AlgebraicIndependent Ω fun i => t i ^ n := by
  rw [algebraicIndependent_iff_injective_aeval] at ht ⊢
  have he : (aeval fun i => t i ^ n : MvPolynomial ι Ω →ₐ[Ω] K) = (aeval t).comp (expand n) := by
    ext i
    simp
  rw [he, AlgHom.coe_comp]
  exact ht.comp (expand_injective hn)
omit [IsAlgClosed k] [CharZero k] hd in
theorem polynomial_rings_eq_lem_7008 {y : S.ι → Ω} {q : T.ι → Ω} {y' : S.ι → K} {q' : T.ι → K}
    (h : polyIdealPrimeDef k (Sum.elim y q) = polyIdealPrimeDef k (Sum.elim y' q')) :
    polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 y) (T.matrix_linear_exists_lem_20 q)) = polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 y') (T.matrix_linear_exists_lem_20 q')) := by
  have key : ∀ {M : Type} [Field M] [Algebra k M] (a : S.ι → M) (b : T.ι → M),
      polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 a) (T.matrix_linear_exists_lem_20 b)) = (polyIdealPrimeDef k (Sum.elim a b)).comap
        (bind₁ (Sum.elim (fun i => rename Sum.inl (S.F i)) (fun j => rename Sum.inr (T.F j)))) := by
    intro M _ _ a b
    ext P
    simp only [polyIdealPrimeDef, RingHom.mem_ker, Ideal.mem_comap, aeval_bind₁]
    congr! 2
    ext (i | j) <;> simp [ArtinGaloisNs1976.matrix_linear_exists_lem_20, aeval_rename]
  rw [key, key, h]
omit [IsAlgClosed k] [CharZero k] hd in
theorem polynomial_rings_iff_lem_308 (j : Ω →ₐ[k] K) (y : σ → Ω) (q : T.ι → Ω) :
    linear_recurrence_le_lem (j ∘ q) ⊆ adjoin k (linear_recurrence_le_lem (j ∘ y) ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 (j ∘ q))) ↔ linear_recurrence_le_lem q ⊆ adjoin k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 q)) := by
  have hj : Function.Injective j := (j : Ω →+* K).injective
  rw [polynomial_rings_exists_lem_498, polynomial_rings_exists_lem_498, core_arithmetic_eq_lem_4674, polynomial_rings_exists_lem_498, ← Set.image_union, ← IntermediateField.adjoin_map,
    IntermediateField.coe_map, Set.image_subset_image_iff hj]
theorem polynomial_rings_subset_lem_28 {y : S.ι → Ω} {q : T.ι → Ω} (hs : mvpolyPolyIdealDef_114 k (S.matrix_linear_exists_lem_20 y) (T.matrix_linear_exists_lem_20 q) = mvpolyPolyIdealDef_114 k y q)
    (hr : linear_recurrence_le_lem q ⊆ adjoin k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 q))) {y' : S.ι → K} {q' : T.ι → K} (h : polyIdealPrimeDef k (Sum.elim y' q') = mvpolyPolyIdealDef_114 k y q) :
    polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20 y') (T.matrix_linear_exists_lem_20 q')) = mvpolyPolyIdealDef_114 k y q ∧ linear_recurrence_le_lem q' ⊆ adjoin k (linear_recurrence_le_lem y' ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 q')) := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := polynomial_rings_exists_lem_518 k Ω
  have hS : 0 < S.d := by have := S.two_le; omega
  have coeff_ne_zero_of_val_lem : ∀ i, t i ≠ 0 := ht.ne_zero
  have hx : polyIdealPrimeDef k (Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q))) = mvpolyPolyIdealDef_114 k y q := polynomial_rings_eq_lem_6172 ht y q
  have h_step_hyp_57324 : ∀ (c : L) (w : S.ι → Ω), S.matrix_linear_exists_lem_20 (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ S.matrix_linear_exists_lem_20 w) := by
    intro c w
    rw [artin_galois_eq_lem_66]
    exact congrArg _ (core_arithmetic_eq_lem_4674 S (IsScalarTower.toAlgHom k Ω L) w)
  have h_step_hyp_22470 : ∀ (c : L) (w : T.ι → Ω), T.matrix_linear_exists_lem_20 (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ T.matrix_linear_exists_lem_20 w) := by
    intro c w
    rw [artin_galois_eq_lem_66, hd]
    exact congrArg _ (core_arithmetic_eq_lem_4674 T (IsScalarTower.toAlgHom k Ω L) w)
  have deriv_coeff_nat_deg_le_lem_6 : polyIdealPrimeDef k (Sum.elim (t 0 ^ S.d • (algebraMap Ω L ∘ S.matrix_linear_exists_lem_20 y)) (t 1 ^ S.d • (algebraMap Ω L ∘ T.matrix_linear_exists_lem_20 q))) =
      mvpolyPolyIdealDef_114 k (S.matrix_linear_exists_lem_20 y) (T.matrix_linear_exists_lem_20 q) := polynomial_rings_eq_lem_6172 (polynomial_rings_eq_lem_2844 ht hS) (S.matrix_linear_exists_lem_20 y) (T.matrix_linear_exists_lem_20 q)
  refine ⟨?_, ?_⟩
  · rw [← polynomial_rings_eq_lem_7008 S T (hx.trans h.symm), h_step_hyp_57324, h_step_hyp_22470, deriv_coeff_nat_deg_le_lem_6, hs]
  · obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := MvpolyPolyStruct6 (hx.trans h.symm)
    have hy' : y' = j' ∘ (x₀ ∘ Sum.inl) := by rw [← Function.comp_assoc, hj']; rfl
    have hq' : q' = j' ∘ (x₀ ∘ Sum.inr) := by rw [← Function.comp_assoc, hj']; rfl
    have hy₁ : j ∘ (x₀ ∘ Sum.inl) = t 0 • (algebraMap Ω L ∘ y) := by rw [← Function.comp_assoc, hj]; rfl
    have hq₁ : j ∘ (x₀ ∘ Sum.inr) = t 1 • (algebraMap Ω L ∘ q) := by rw [← Function.comp_assoc, hj]; rfl
    rw [hy', hq', polynomial_rings_iff_lem_308, ← polynomial_rings_iff_lem_308 T j, hy₁, hq₁, h_step_hyp_22470, convex_measure_prop_of_zmod_lem_308 _ (coeff_ne_zero_of_val_lem 0),
      convex_measure_prop_of_zmod_lem_308 _ (coeff_ne_zero_of_val_lem 1), convex_measure_prop_of_zmod_lem_308 _ (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1))]
    have hr' := (polynomial_rings_iff_lem_308 T (IsScalarTower.toAlgHom k Ω L) y q).2 hr
    rw [core_arithmetic_eq_lem_4674] at hr'
    exact hr'
end pair

end
end ArtinGaloisNs3042.PolynomialRingsNs762
