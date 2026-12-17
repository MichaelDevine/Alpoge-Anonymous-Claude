import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs6632

open Height Finset

theorem place_ring_hom_eq_of_number_field_lem_4 {K : Type} [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, g w ^ w.mult = ∏ φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => g (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem card_eq_lem_34 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (ψ : L →+* ℂ) :
    Nat.card {φ : F →+* ℂ // φ.comp (algebraMap L F) = ψ} = finrank L F := by
  let _ : Algebra L ℂ := ψ.toAlgebra
  rw [← AlgHom.card L F ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { toRingHom := φ.1, commutes' := fun a => RingHom.congr_fun φ.2 a }
      invFun := fun f => ⟨f.toRingHom, by ext a; exact f.commutes a⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

theorem place_finrank_of_number_field_lem_4 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (f : InfinitePlace L → ℝ) :
    ∏ w : InfinitePlace F, f (w.comap (algebraMap L F)) ^ w.mult =
      (∏ v : InfinitePlace L, f v ^ v.mult) ^ finrank L F := by
  classical
  rw [place_ring_hom_eq_of_number_field_lem_4 (fun w => f (w.comap (algebraMap L F))), place_ring_hom_eq_of_number_field_lem_4 f, ← Finset.prod_pow]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : F →+* ℂ => φ.comp (algebraMap L F))
    (fun φ => f (InfinitePlace.mk (φ.comp (algebraMap L F))))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f (InfinitePlace.mk ψ))
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← card_eq_lem_34 (F := F) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem finrank_alg_hom_eq_of_number_field_lem_9 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Finite ι] (y : ι → 𝓞 L) (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap L F (y i)) = mulHeight (fun i => (y i : L)) ^ finrank L F := by
  classical
  set y' : ι → 𝓞 F := fun i => algebraMap (𝓞 L) (𝓞 F) (y i) with hy'
  have hc : ∀ i, ((y' i : 𝓞 F) : F) = algebraMap L F (y i) := fun i => rfl
  have hyL : (fun i => (y i : L)) ≠ 0 := by
    intro h; apply hy; funext i; exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have aux_sym_8175 : (fun i => algebraMap L F (y i)) ≠ 0 := by
    intro h; apply hyL; funext i; exact (algebraMap L F).injective (by simpa using congrFun h i)
  have h_step_44101 : y' ≠ 0 := by
    intro h; apply aux_sym_8175; funext i; rw [← hc i, congrFun h i]; simp
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one h_step_44101
  have h_step_26873 : Ideal.span (Set.range y') =
      Ideal.map (algebraMap (𝓞 L) (𝓞 F)) (Ideal.span (Set.range y)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [h_step_26873, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 F) F] at h2
  rw [NumberField.mulHeight_eq aux_sym_8175, NumberField.mulHeight_eq hyL]
  have hinf := place_finrank_of_number_field_lem_4 (F := F) (fun v : InfinitePlace L => ⨆ i, v (y i : L))
  simp only [InfinitePlace.comap_apply] at hinf
  rw [hinf]
  set N : ℝ := (Ideal.absNorm (Ideal.span (Set.range y)) : ℝ)
  have hN : N ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have e1 : ∏ᶠ (v : FinitePlace L), ⨆ i, v (y i : L) = N⁻¹ := eq_inv_of_mul_eq_one_right h1
  have e2 : ∏ᶠ (v : FinitePlace F), ⨆ i, v (algebraMap L F (y i)) = (N ^ finrank L F)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    push_cast at h2; simpa [hc, N] using h2
  rw [e1, e2, mul_pow, inv_pow]

theorem finrank_alg_hom_eq_of_number_field_lem_6 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    mulHeight (fun i => algebraMap L F (x i)) = mulHeight x ^ finrank L F := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [mulHeight_zero]
  have hint : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i); exact ⟨n, hn, h⟩
  choose n hn hni using hint
  set M : ℕ := ∏ i, n i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have h_step_27188 : ∀ i, IsIntegral ℤ ((M : L) * x i) := fun i => by
    have : (M : L) * x i = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * ((n i : L) * x i) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [this]; exact IsIntegral.mul (isIntegral_natCast _) (hni i)
  let y : ι → 𝓞 L := fun i => ⟨(M : L) * x i, h_step_27188 i⟩
  have hy : y ≠ 0 := by
    intro h; apply hx; funext i
    have h3 : (M : L) * x i = 0 := by
      have := congrArg (fun t : 𝓞 L => (t : L)) (congrFun h i)
      exact this.trans (by simp)
    exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast hM)
  have eL : (fun i => (y i : L)) = (M : L) • x := by funext i; rfl
  have aux_sym_8653 : (fun i => algebraMap L F (y i)) = (M : F) • fun i => algebraMap L F (x i) := by
    funext i
    show algebraMap L F ((M : L) * x i) = (M : F) * algebraMap L F (x i)
    rw [map_mul, map_natCast]
  have h := finrank_alg_hom_eq_of_number_field_lem_9 (F := F) y hy
  rw [eL, aux_sym_8653, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM),
    mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM)] at h
  exact h

theorem finrank_alg_hom_eq_of_number_field_lem {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    logHeight (fun i => algebraMap L F (x i)) = finrank L F * logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, finrank_alg_hom_eq_of_number_field_lem_6, Real.log_pow]

theorem option_sum_le_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (b : ι → F) : logHeight (fun o : Option ι => o.elim 1 b) ≤ ∑ i, logHeight₁ (b i) := by
  classical
  have h0 : ∀ i, (![b i, 1] : Fin 2 → F) ≠ 0 := fun i h => by simpa using congrFun h 1
  have aux_sym_8200 := logHeight_fun_prod_eq (x := fun i => (![b i, 1] : Fin 2 → F)) h0
  simp only [← logHeight₁_eq_logHeight] at aux_sym_8200
  rw [← aux_sym_8200]
  let f : Option ι → ι → Fin 2 := fun o a => o.elim 1 fun i => if a = i then 0 else 1
  have hf : (fun o : Option ι => o.elim 1 b) =
      (fun I : ι → Fin 2 => ∏ a, (![b a, 1] : Fin 2 → F) (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, f, Option.elim_some]
      rw [Finset.prod_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · simp
  rw [hf]
  exact logHeight_comp_le _ _

end AuxNs6632

namespace AuxNs6632

open Height Finset

def pull {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C) (hι : Function.Injective ι)
    (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) : A →+* B where
  toFun a := (h a).choose
  map_one' := hι (by rw [← (h 1).choose_spec, map_one, map_one])
  map_mul' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a * b), map_mul ι, hs a, hs b, map_mul f])
  map_zero' := hι (by rw [← (h 0).choose_spec, map_zero, map_zero])
  map_add' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a + b), map_add ι, hs a, hs b, map_add f])

theorem aux_eq_lem_925 {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C)
    (hι : Function.Injective ι) (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) (a : A) :
    ι (pull ι hι f h a) = f a := (h a).choose_spec.symm

theorem aux_sym_33 {F : Type} [Field F] [NumberField F] [Algebra F aux_sym_7787] {ι : Type} [Fintype ι]
    (b : ι → F) :
    (finrank ℚ F : ℝ) * AuxNs5946.aux_decl_136 (fun o : Option ι => o.elim 1 fun i => algebraMap F aux_sym_7787 (b i))
      ≤ ∑ i, logHeight₁ (b i) := by
  classical
  set x : Option ι → aux_sym_7787 := fun o => o.elim 1 fun i => algebraMap F aux_sym_7787 (b i) with h_step_5469
  let φ : F →ₐ[ℚ] aux_sym_7787 := (algebraMap F aux_sym_7787).toRatAlgHom
  have hle : AuxNs5946.intermediateFieldDef_76 x ≤ φ.fieldRange := by
    rw [AuxNs5946.intermediateFieldDef_76, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
    cases o with
    | none => exact ⟨1, map_one φ⟩
    | some i => exact ⟨b i, rfl⟩
  have hpre : ∀ l : AuxNs5946.intermediateFieldDef_76 x, ∃ a : F, algebraMap (AuxNs5946.intermediateFieldDef_76 x) aux_sym_7787 l =
      algebraMap F aux_sym_7787 a := fun l => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp (hle l.2)
    exact ⟨a, ha.symm⟩
  let e : AuxNs5946.intermediateFieldDef_76 x →+* F :=
    pull (algebraMap F aux_sym_7787) (algebraMap F aux_sym_7787).injective (algebraMap (AuxNs5946.intermediateFieldDef_76 x) aux_sym_7787) hpre
  let _ : Algebra (AuxNs5946.intermediateFieldDef_76 x) F := e.toAlgebra
  have : IsScalarTower ℚ (AuxNs5946.intermediateFieldDef_76 x) F := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ F)
      ((algebraMap (AuxNs5946.intermediateFieldDef_76 x) F).comp (algebraMap ℚ (AuxNs5946.intermediateFieldDef_76 x)))) r
  let aux_sym_2846 : Option ι → AuxNs5946.intermediateFieldDef_76 x := fun o =>
    ⟨x o, IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩⟩
  have hxL : (fun o => algebraMap (AuxNs5946.intermediateFieldDef_76 x) F (aux_sym_2846 o)) =
      fun o : Option ι => o.elim 1 b := by
    funext o
    apply (algebraMap F aux_sym_7787).injective
    rw [show algebraMap (AuxNs5946.intermediateFieldDef_76 x) F (aux_sym_2846 o) = e (aux_sym_2846 o) from rfl, aux_eq_lem_925]
    cases o with
    | none => simp [aux_sym_2846, x]
    | some i => rfl
  have aux_sym_5060 := finrank_alg_hom_eq_of_number_field_lem (F := F) aux_sym_2846
  rw [hxL] at aux_sym_5060
  have hH : AuxNs5946.aux_decl_136 x = logHeight aux_sym_2846 / (finrank ℚ (AuxNs5946.intermediateFieldDef_76 x) : ℝ) := rfl
  have hrank := Module.finrank_mul_finrank ℚ (AuxNs5946.intermediateFieldDef_76 x) F
  have hpos : (0 : ℝ) < finrank ℚ (AuxNs5946.intermediateFieldDef_76 x) := by exact_mod_cast Module.finrank_pos
  calc (finrank ℚ F : ℝ) * AuxNs5946.aux_decl_136 x
      = finrank (AuxNs5946.intermediateFieldDef_76 x) F * logHeight aux_sym_2846 := by
        rw [hH, ← hrank]; push_cast; field_simp
    _ = logHeight (fun o : Option ι => o.elim 1 b) := aux_sym_5060.symm
    _ ≤ ∑ i, logHeight₁ (b i) := option_sum_le_lem b

theorem aux_sym_472 {K : Type} [Field K] [Algebra aux_sym_7787 K] (j : K →+* K) (c : aux_sym_7787) :
    ∃ c', j (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K c' := by
  obtain ⟨p, hp0, hpc⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)
  set q : Polynomial aux_sym_7787 := p.map (Int.castRingHom aux_sym_7787)
  have aux_sym_2439 : q ≠ 0 := by
    simpa [q] using (Polynomial.map_ne_zero_iff (Int.castRingHom aux_sym_7787).injective_int).mpr hp0
  have aux_sym_5102 : (q.map (algebraMap aux_sym_7787 K)).eval (j (algebraMap aux_sym_7787 K c)) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have : (algebraMap aux_sym_7787 K).comp (Int.castRingHom aux_sym_7787) = j.comp (Int.castRingHom K) :=
      RingHom.ext_int _ _
    rw [this, ← Polynomial.hom_eval₂]
    have h2 : Polynomial.eval₂ (Int.castRingHom K) (algebraMap aux_sym_7787 K c) p =
        algebraMap aux_sym_7787 K (Polynomial.eval₂ (Int.castRingHom aux_sym_7787) c p) := by
      rw [Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _
    rw [h2]
    have h3 : Polynomial.eval₂ (Int.castRingHom aux_sym_7787) c p = 0 := by
      rw [Polynomial.aeval_def] at hpc
      rwa [show algebraMap ℤ aux_sym_7787 = Int.castRingHom aux_sym_7787 from RingHom.ext_int _ _] at hpc
    rw [h3, map_zero, map_zero]
  have hmem : j (algebraMap aux_sym_7787 K c) ∈ (q.map (algebraMap aux_sym_7787 K)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero aux_sym_2439)]; exact aux_sym_5102
  rw [(IsAlgClosed.splits q).roots_map (algebraMap aux_sym_7787 K), Multiset.mem_map] at hmem
  obtain ⟨c', -, hc'⟩ := hmem
  exact ⟨c', hc'.symm⟩

theorem alg_hom_eq_of_intermediate_field_ring_hom_lem {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F aux_sym_7787]
    [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F aux_sym_7787 K]
    (ρ : (aux_sym_7787 ≃ₐ[F] aux_sym_7787) →* (K ≃+* K))
    (h_step_36804 : ∀ γ c, ρ γ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c))
    (h_step_18911 : ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a)
    (hadj : IntermediateField.adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤)
    (j : K ≃+* K) (hj : ∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) :
    ∃ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∀ y, j y = ρ γ y := by
  have hi : Function.Injective (algebraMap aux_sym_7787 K) := (algebraMap aux_sym_7787 K).injective
  let g := pull (algebraMap aux_sym_7787 K) hi ((j : K →+* K).comp (algebraMap aux_sym_7787 K))
    (aux_sym_472 (j : K →+* K))
  let g' := pull (algebraMap aux_sym_7787 K) hi ((j.symm : K →+* K).comp (algebraMap aux_sym_7787 K))
    (aux_sym_472 (j.symm : K →+* K))
  have hg : ∀ c, algebraMap aux_sym_7787 K (g c) = j (algebraMap aux_sym_7787 K c) := fun c =>
    aux_eq_lem_925 _ hi _ _ c
  have hg' : ∀ c, algebraMap aux_sym_7787 K (g' c) = j.symm (algebraMap aux_sym_7787 K c) := fun c =>
    aux_eq_lem_925 _ hi _ _ c
  have h1 : g.comp g' = RingHom.id aux_sym_7787 := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.apply_symm_apply]
  have h2 : g'.comp g = RingHom.id aux_sym_7787 := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.symm_apply_apply]
  let γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787 := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom g g' h1 h2) fun a => by
    apply hi
    show algebraMap aux_sym_7787 K (g _) = _
    rw [hg, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K₀ K, hj]
  refine ⟨γ, fun y => ?_⟩
  have hle : Subfield.closure (Set.range (algebraMap aux_sym_7787 K) ∪ Set.range (algebraMap K₀ K)) ≤
      RingHom.eqLocusField (j : K →+* K) ((ρ γ : K ≃+* K) : K →+* K) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · show j (algebraMap aux_sym_7787 K c) = ρ γ (algebraMap aux_sym_7787 K c)
      rw [h_step_36804, ← hg]; rfl
    · show j (algebraMap K₀ K a) = ρ γ (algebraMap K₀ K a)
      rw [hj, h_step_18911]
  rw [← IntermediateField.adjoin_toSubfield, hadj, IntermediateField.top_toSubfield] at hle
  exact hle (Subfield.mem_top y)

end AuxNs6632

theorem AuxNs6632 : auxDef_13860 := by
  intro h_step_50758 F K₀ _ _ _ _ h_step_36822 K _ _ _ _ _ _ _ _ X d hadj hx hD n z G hP
  obtain ⟨⟨ρ, h_step_36804, h_step_18911⟩, hfix, -⟩ := h_step_50758 F K₀ h_step_36822 K X d hadj hx hD
  obtain ⟨h_step_36070, h_step_41509, h_step_7652, aux_sym_8921⟩ := hP
  have hinj : Function.Injective (algebraMap F aux_sym_7787) := (algebraMap F aux_sym_7787).injective
  have hsupp : (G.map (algebraMap F aux_sym_7787)).support = G.support :=
    MvPolynomial.support_map_of_injective G hinj
  have h_step_46747 : AuxNs2369.AuxNs3650 n (fun i => algebraMap K₀ K (z i))
      (G.map (algebraMap F aux_sym_7787)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ IntermediateField.adjoin F (Set.range z) := h_step_36070 ▸ IntermediateField.mem_top
      let φ := IsScalarTower.toAlgHom F K₀ K
      have h1 : φ a ∈ (IntermediateField.adjoin F (Set.range z)).map φ := ⟨a, ha, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      have hle : IntermediateField.adjoin F (Set.range (φ ∘ z)) ≤
          (IntermediateField.adjoin aux_sym_7787
            (Set.range fun i => algebraMap K₀ K (z i))).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin aux_sym_7787 _ hy
      exact hle h1
    · intro h
      exact h_step_41509 (MvPolynomial.map_injective _ hinj (by rw [h, map_zero]))
    · rw [MvPolynomial.aeval_map_algebraMap]
      show MvPolynomial.aeval (algebraMap K₀ K ∘ z) G = 0
      rw [MvPolynomial.aeval_algebraMap_apply, h_step_7652, map_zero]
    · unfold MvPolynomial.totalDegree
      rw [hsupp]
      exact aux_sym_8921
  let C : AuxNs1909 F K n :=
    { ρ := ρ
      z := fun i => algebraMap K₀ K (z i)
      G := G.map (algebraMap F aux_sym_7787)
      aux_sym_1933 := h_step_36804
      fix := fun γ i => h_step_18911 γ (z i)
      aux_sym_3472 := h_step_46747
      rat := fun m => ⟨G.coeff m, (MvPolynomial.coeff_map _ _ _).symm⟩ }
  have hH : C.H = AuxNs5946.aux_decl_136 (fun o : Option (G.map (algebraMap F aux_sym_7787)).support =>
      o.elim 1 fun m => algebraMap F aux_sym_7787 (G.coeff m)) := by
    show ht _ = _
    unfold ht
    congr 1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    refine (AuxNs6632.aux_sym_33 (fun m : (G.map (algebraMap F aux_sym_7787)).support => G.coeff m)).trans
      (le_of_eq ?_)
    rw [Finset.sum_coe_sort (G.map (algebraMap F aux_sym_7787)).support
      (fun m => Height.logHeight₁ (G.coeff m)),
      hsupp]
    rfl
  · rw [hH]
    unfold AuxNs5946.aux_decl_136
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  · intro y
    constructor
    · intro hy
      refine hfix y fun j hj => ?_
      obtain ⟨γ, hγ⟩ := AuxNs6632.alg_hom_eq_of_intermediate_field_ring_hom_lem ρ h_step_36804 h_step_18911 hadj j hj
      rw [hγ]
      exact hy γ fun a => γ.commutes a
    · rintro ⟨a, rfl⟩ γ _
      exact h_step_18911 γ a
  · intro E _ _ y hy γ hγ
    have hle : Subfield.closure (Set.range (algebraMap K₀ K) ∪
        Set.range fun a : E => algebraMap aux_sym_7787 K (up a)) ≤
        RingHom.eqLocusField ((ρ γ : K ≃+* K) : K →+* K) (RingHom.id K) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact h_step_18911 γ a
      · show ρ γ (algebraMap aux_sym_7787 K (up a)) = algebraMap aux_sym_7787 K (up a)
        rw [h_step_36804, hγ]
    exact hle hy

end aux_sym_5167.AuxNs6225.Scheme
