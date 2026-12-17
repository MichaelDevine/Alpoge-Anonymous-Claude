import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs2431

variable {E K : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K] [Algebra aux_sym_7787 K]

theorem alg_hom_mem_lem_61 {y : K} (hy : IsAlgebraic aux_sym_7787 y) : y ∈ (algebraMap aux_sym_7787 K).range := by
  have hi := hy.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have := IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787 (minpoly.irreducible hi)
  exact Polynomial.natDegree_eq_of_degree_eq_some this

section
variable (C : AuxNs2369 E)

theorem of_scheme_lem_82 (hS : Scheme.AuxStruct70) {t : C.field} (ht : Transcendental E t) :
    AuxNs2369.auxDef_12956 E t := by
  have h_step_36822 := (hS.aux_sym_4681 E C).1
  have hsep := hS.aux_sym_4098 E C.field h_step_36822.1
  have := hsep.1 t ht
  exact ⟨ht, inferInstance⟩

theorem aux_lem_472 (hS : Scheme.AuxStruct70) {t : C.field} (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field =>
      s • AuxNs2369.aux_decl_196 E m (KaehlerDifferential.D E C.field t) :=
  (hS.powers E C.field (hS.aux_sym_4681 E C).1.1 t m (of_scheme_lem_82 C hS ht)).1

theorem aux_sym_4344 (hS : Scheme.AuxStruct70) {t : C.field} (ht : Transcendental E t) (m : ℕ) (c : C.field) :
    AuxNs2369.aux_decl_196 E m (c • KaehlerDifferential.D E C.field t) =
      c ^ m • AuxNs2369.aux_decl_196 E m (KaehlerDifferential.D E C.field t) := by
  have := (hS.powers E C.field (hS.aux_sym_4681 E C).1.1 t m (of_scheme_lem_82 C hS ht)).2 (fun _ => c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem aux_lem_14399 : Algebra.IsAlgebraic E aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) E

theorem aux_lem_24965 [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
    [IsScalarTower E aux_sym_7787 K]
    (hS : Scheme.AuxStruct70) (a : aux_sym_7787) (h : algebraMap aux_sym_7787 K a ∈ Set.range (algebraMap C.field K)) :
    ∃ c : E, up c = a := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsAlgebraic E (algebraMap aux_sym_7787 K a) := ((aux_lem_14399 (E := E)).isAlgebraic a).algebraMap
  rw [← hφ] at h1
  have h2 : IsAlgebraic E φ := (isAlgebraic_algebraMap_iff (algebraMap C.field K).injective).1 h1
  obtain ⟨c, hc⟩ := (hS.aux_sym_4681 E C).1.2 φ h2
  refine ⟨c, (algebraMap aux_sym_7787 K).injective ?_⟩
  rw [← hφ, ← hc, ← IsScalarTower.algebraMap_apply E aux_sym_7787 K,
    ← IsScalarTower.algebraMap_apply E C.field K]

end

section
variable (C : AuxNs2369 E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E aux_sym_7787 K]

theorem aux_lem_4755 (X : Frame aux_sym_7787 K) {t : C.field} (ht : algebraMap C.field K t = X.x) :
    Transcendental E t := by
  intro halg
  have h1 : IsAlgebraic E (algebraMap C.field K t) := halg.algebraMap
  have h2 : IsAlgebraic aux_sym_7787 X.x := ht ▸ h1.tower_top aux_sym_7787
  obtain ⟨c, hc⟩ := alg_hom_mem_lem_61 h2
  have := X.hD
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem aux_eq_lem_128 (X : Frame aux_sym_7787 K) {t : C.field} (ht : algebraMap C.field K t = X.x)
    (d : Derivation E C.field C.field)
    (hd : ∀ u, KaehlerDifferential.D E C.field u = d u • KaehlerDifferential.D E C.field t)
    (a : C.field) : X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
  let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
  have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  rw [hδ, hδ, ht, X.hD, Algebra.smul_def, mul_one] at key
  exact key

theorem aux_eq_lem_10932 {n : ℕ} (a : Fin n → E) (v : Fin n → C.field) :
    algebraMap C.field K (∑ j, a j • v j) = ∑ j, up (a j) • algebraMap C.field K (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply E aux_sym_7787 K,
    ← Algebra.smul_def]

theorem aux_lem_36 {n : ℕ} (v : Fin n → C.field) (φ : C.field)
    (hφ : φ ∈ Submodule.span E (Set.range v)) :
    algebraMap C.field K φ ∈
      Submodule.span aux_sym_7787 (Set.range fun i => algebraMap C.field K (v i)) := by
  have : Submodule.span E (Set.range v) ≤
      ((Submodule.span aux_sym_7787 (Set.range fun i => algebraMap C.field K (v i))).restrictScalars
        E).comap
        (IsScalarTower.toAlgHom E C.field K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this hφ

theorem eq_of_place_lem_53 (σ : aux_sym_7787 →+* ℂ) (v : InfinitePlace E) (h : ∀ a : E, ‖σ (up a)‖ = v a) :
    InfinitePlace.mk (σ.comp (algebraMap E aux_sym_7787)) = v := by
  ext a
  rw [InfinitePlace.apply]
  exact h a

variable [AuxNs699 aux_sym_7787 K]

theorem aux_decl_442 (hS : Scheme.AuxStruct70) (h_step_28865 : Scheme.numberFieldDerivationAlgHomDef) (h_step_50758 : Scheme.AuxNs92) (h_step_18731 : Scheme.algHomDef_251)
    (h_step_30675 : Scheme.finrankSubmoduleLinIndepDef_3) (aux_sym_6448 : Scheme.numberFieldDef_99) (h_step_33883 : ringHomAlgHomComplexDef_22)
    (hL : aux_sym_5838 C (algebraMap C.field K)) (X : Frame aux_sym_7787 K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    placeMatrixDef E (Set.range (algebraMap C.field K)) X m h → auxDef_6386 C m h := by
  intro hF n t s γ γ' aux_sym_6778 hs h_step_26873 hinf hfin hunit
  have h_step_10901 := aux_lem_4755 C X ht₀
  obtain ⟨d, hdt, h_step_45764, hreg, -, aux_sym_5417⟩ := h_step_28865 E C t₀ h_step_10901
  have h_step_36822 := (hS.aux_sym_4681 E C).1
  have hXD := aux_eq_lem_128 C X ht₀ d h_step_45764
  have hadj : adjoin aux_sym_7787 (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := h_step_50758 E C.field h_step_36822 K X d hadj hx hXD
  have h_step_34673 := h_step_18731 E C.field h_step_36822 K X d hadj hx hXD
  have h_step_37831 := h_step_30675 E C.field h_step_36822 K X d hadj hx hXD
  obtain ⟨c, hc0, hc⟩ := aux_sym_6448 E C m t t₀ hm aux_sym_6778 h_step_10901
  have hbij := aux_lem_472 C hS h_step_10901 m
  have hmem : ∀ φ,
      φ • AuxNs2369.aux_decl_196 E m (KaehlerDifferential.D E C.field t₀) ∈ C.submoduleIInfDef_2 ∅ m ↔
      φ ∈ Submodule.span E (Set.range fun i => s i * c) := by
    intro φ
    rw [← h_step_26873, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, hbij.1 ?_⟩
      show (∑ i, a i • (s i * c)) • _ = φ • _
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
  have hsum : ∀ a : Fin n → E, algebraMap C.field K ((∑ j, a j • s j) * c) =
      ∑ j, up (a j) • algebraMap C.field K (s j * c) := by
    intro a
    rw [Finset.sum_mul, ← aux_eq_lem_10932 C a (fun j => s j * c)]
    simp only [smul_mul_assoc]
  have hli : LinearIndependent E fun i => s i * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  refine hF n (fun i => algebraMap C.field K (s i * c)) γ γ'
    ⟨fun i => ⟨_, rfl⟩, ⟨hG.2.2 n _ hli, ?_⟩, fun v => ⟨(hinf v).1, ?_⟩,
      fun v => ⟨(hfin v).1, ?_⟩, hunit⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (h_step_34673 m (s i * c)).1
        ((hreg m (s i * c)).1 ((hmem _).2 (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [(h_step_37831 m).1, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact aux_lem_36 C _ φ ((hmem φ).1 ((hreg m φ).2 hφ))
  · intro i σ hσ
    have h1 := (hinf v).2 i _ (eq_of_place_lem_53 σ v hσ)
    rw [(hc _).2, ← h_step_33883 E K C (algebraMap C.field K) hL σ m, ht₀, hsum] at h1
    exact h1
  · intro i v' V hv' hV
    have h1 := (hfin v).2 i
    rw [(hc _).1] at h1
    obtain ⟨c', h_step_11773, u, hu⟩ := aux_sym_5417 m _ v.1 h1 (V.comap (algebraMap C.field K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E aux_sym_7787 K, hV, hv']
      rfl)
    refine ⟨algebraMap C.field K c', h_step_11773, algebraMap C.field K u, ⟨u, rfl⟩, ?_⟩
    rw [hXD u, ← map_div₀, ← map_pow, ← map_mul, ← hu, hsum]

end

section
variable (C : AuxNs2369 E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]

theorem aux_decl_354 (hS : Scheme.AuxStruct70) (h_step_28865 : Scheme.numberFieldDerivationAlgHomDef) (h_step_50758 : Scheme.AuxNs92) (h_step_18731 : Scheme.algHomDef_251)
    (h_step_51543 : Scheme.algHomSubfieldDef) (h_step_33883 : ringHomAlgHomComplexDef_22) (hPL : AuxNs1230)
    (hL : aux_sym_5838 C (algebraMap C.field K)) (X : Frame aux_sym_7787 K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (h : ℝ) :
    auxDef_6386 C m h → placeMatrixDef E (Set.range (algebraMap C.field K)) X m h := by
  intro hV N f γ γ' hF
  have h_step_10901 := aux_lem_4755 C X ht₀
  obtain ⟨d, hdt, h_step_45764, hreg, -, -⟩ := h_step_28865 E C t₀ h_step_10901
  have h_step_36822 := (hS.aux_sym_4681 E C).1
  have hXD := aux_eq_lem_128 C X ht₀ d h_step_45764
  have hadj : adjoin aux_sym_7787 (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := h_step_50758 E C.field h_step_36822 K X d hadj hx hXD
  have h_step_34673 := h_step_18731 E C.field h_step_36822 K X d hadj hx hXD
  choose s hs using hF.mem
  obtain rfl : f = fun j => algebraMap C.field K (s j) := funext fun j => (hs j).symm
  have hbij := aux_lem_472 C hS h_step_10901 m
  have hli : LinearIndependent E s := by
    have h1 : LinearIndependent E (fun j => algebraMap C.field K (s j)) :=
      hF.basis.1.restrict_scalars' E
    exact LinearIndependent.of_comp (IsScalarTower.toAlgHom E C.field K).toLinearMap h1
  refine hV N t₀ s γ γ' h_step_10901 hli ?_ (fun v => ⟨(hF.inf v).1, ?_⟩) (fun v => ⟨(hF.fin v).1, ?_⟩)
    hF.unit
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hreg m (s i)).2 ((h_step_34673 m (s i)).2 (hF.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
    · intro ω hω
      obtain ⟨φ, rfl⟩ := hbij.2 ω
      have hφ : algebraMap C.field K φ ∈ X.R m 0 := (h_step_34673 m φ).1 ((hreg m φ).1 hω)
      have h_step_22458 : φ ∈ Submodule.span E (Set.range s) := by
        by_contra hn
        have h2 := hG.2.2 (N + 1) (Fin.cons φ s) (linearIndependent_finCons.2 ⟨hli, hn⟩)
        rw [Fin.comp_cons] at h2
        exact (linearIndependent_finCons.1 h2).2 (hF.basis.2 ▸ hφ)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 h_step_22458
      show (∑ i, a i • s i) • _ ∈ _
      rw [Finset.sum_smul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i σ hσ
    let _ : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E aux_sym_7787 := aux_lem_14399
    let σ' : aux_sym_7787 →+* ℂ := (IsAlgClosed.lift (R := E) (S := aux_sym_7787) (M := ℂ)).toRingHom
    have hσ' : σ'.comp (algebraMap E aux_sym_7787) = σ := by
      ext a
      exact (IsAlgClosed.lift (R := E) (S := aux_sym_7787) (M := ℂ)).commutes a
    have h1 := (hF.inf v).2 i σ' (fun a => by
      rw [← hσ, InfinitePlace.apply, ← hσ']
      rfl)
    have h2 := h_step_33883 E K C (algebraMap C.field K) hL σ' m (∑ j, γ v i j • s j) t₀
    rw [hσ', ht₀, aux_eq_lem_10932] at h2
    rw [hS.fld_464, ← h2]
    exact h1
  · intro i W hW
    obtain ⟨T, hT⟩ := hPL.ext E
    let K' := (algebraMap C.field K).fieldRange
    have hsurj : Function.Surjective (algebraMap C.field K).rangeRestrictField := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨x, rfl⟩
    let e : C.field ≃+* K' := RingEquiv.ofBijective (algebraMap C.field K).rangeRestrictField
      ⟨(algebraMap C.field K).rangeRestrictField.injective, hsurj⟩
    have he : ∀ x, (e x : K) = algebraMap C.field K x := fun x => rfl
    let W' : ValuationSubring K' := W.comap e.symm.toRingHom
    obtain ⟨V, hVl, hVW⟩ := h_step_51543 K K' W' (T.fin v) (by rw [RingHom.coe_fieldRange]; exact hadj)
      (hT.fin v) (fun a ha => by
        obtain ⟨c, rfl⟩ := aux_lem_24965 C hS a (RingHom.mem_fieldRange.1 ha)
        have : e.symm ⟨algebraMap aux_sym_7787 K (up c), ha⟩ = algebraMap E C.field c := by
          rw [RingEquiv.symm_apply_eq]
          apply Subtype.ext
          show algebraMap aux_sym_7787 K (up c) = _
          rw [he]
          exact (IsScalarTower.algebraMap_apply E aux_sym_7787 K c).symm.trans
            (IsScalarTower.algebraMap_apply E C.field K c)
        rw [ValuationSubring.mem_comap]
        change e.symm _ ∈ W ↔ _
        rw [this, hW, T.aux_sym_5051]
        rfl)
    obtain ⟨c, h_step_5169, u, ⟨u₀, rfl⟩, hu⟩ := (hF.fin v).2 i (T.fin v) V (T.aux_sym_5051 v) hVl
    rw [hXD, ← map_div₀, ← map_pow, ← aux_eq_lem_10932] at hu
    have h_step_29771 : AuxNs2369.aux_decl_196 E m ((u₀⁻¹) • KaehlerDifferential.D E C.field u₀) =
        (d u₀ / u₀) ^ m • AuxNs2369.aux_decl_196 E m (KaehlerDifferential.D E C.field t₀) := by
      rw [h_step_45764, smul_smul, aux_sym_4344 C hS h_step_10901, div_eq_inv_mul]
    by_cases hz : (d u₀ / u₀) ^ m = 0
    · rw [hz, map_zero, mul_zero, map_eq_zero] at hu
      refine ⟨0, W.zero_mem, u₀, ?_⟩
      rw [hu, zero_smul, zero_smul]
    · refine ⟨(∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m, ?_, u₀, ?_⟩
      · have hc : algebraMap C.field K ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m) = c := by
          rw [map_div₀, hu, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 hz), mul_one]
        have h3 := (hVW (e ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m))).1 (by rw [he, hc]; exact h_step_5169)
        rw [ValuationSubring.mem_comap] at h3
        simpa using h3
      · rw [h_step_29771, smul_smul, div_mul_cancel₀ _ hz]

end

end AuxNs2431

theorem AuxNs2431 : auxDef_12244 := by
  intro h_step_33490 hPL hS h_step_28865 h_step_50758 h_step_18731 h_step_30675 h_step_51543 aux_sym_6448 h_step_33883 E K _ _ _ _ _ _ C j hL X m h hx hm
  letI : Algebra C.field K := j.toAlgebra
  letI : Algebra E K := ((algebraMap aux_sym_7787 K).comp (algebraMap E aux_sym_7787)).toAlgebra
  have : IsScalarTower E aux_sym_7787 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hL.1 a).symm
  obtain ⟨t₀, ht₀⟩ := hx
  exact ⟨AuxNs2431.aux_decl_354 C hS h_step_28865 h_step_50758 h_step_18731 h_step_51543 h_step_33883 hPL hL X ht₀ m h,
    AuxNs2431.aux_decl_442 C hS h_step_28865 h_step_50758 h_step_18731 h_step_30675 aux_sym_6448 h_step_33883 hL X ht₀ m hm h⟩

end aux_sym_5167.AuxNs6225.aux_sym_3661
