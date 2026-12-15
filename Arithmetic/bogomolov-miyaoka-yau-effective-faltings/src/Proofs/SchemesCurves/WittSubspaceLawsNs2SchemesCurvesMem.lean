import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace SchemesCurvesNs336

variable {E K : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K]

theorem schemes_curves_mem_lem_376 {y : K} (hy : IsAlgebraic ArtinGaloisStruct462 y) : y ∈ (algebraMap ArtinGaloisStruct462 K).range := by
  have hi := hy.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have := IsAlgClosed.degree_eq_one_of_irreducible ArtinGaloisStruct462 (minpoly.irreducible hi)
  exact Polynomial.natDegree_eq_of_degree_eq_some this

section
variable (C : SmoothCurve E)

theorem schemes_curves_prop_of_scheme_lem_144 (hS : Scheme.SchemesCurvesStruct36) {t : C.field} (ht : Transcendental E t) :
    SmoothCurve.IsDerivCoeffExistsPred2 E t := by
  have h_mem_hyp_2840 := (hS.IsCombinatoricsGraphIffPred16 E C).1
  have hsep := hS.IsMvpolyPolyExistsPred114 E C.field h_mem_hyp_2840.1
  have := hsep.1 t ht
  exact ⟨ht, inferInstance⟩

theorem convex_measure_eq_of_bij_lem (hS : Scheme.SchemesCurvesStruct36) {t : C.field} (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field =>
      s • SmoothCurve.power_2 E m (KaehlerDifferential.D E C.field t) :=
  (hS.powers E C.field (hS.IsCombinatoricsGraphIffPred16 E C).1.1 t m (schemes_curves_prop_of_scheme_lem_144 C hS ht)).1

theorem schemes_curves_eq_of_scheme_lem_452 (hS : Scheme.SchemesCurvesStruct36) {t : C.field} (ht : Transcendental E t) (m : ℕ) (c : C.field) :
    SmoothCurve.power_2 E m (c • KaehlerDifferential.D E C.field t) =
      c ^ m • SmoothCurve.power_2 E m (KaehlerDifferential.D E C.field t) := by
  have := (hS.powers E C.field (hS.IsCombinatoricsGraphIffPred16 E C).1.1 t m (schemes_curves_prop_of_scheme_lem_144 C hS ht)).2 (fun _ => c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem witt_subspace_eq_lem_1524 : Algebra.IsAlgebraic E ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) E

theorem sum_mem_lem_1602 [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
    [IsScalarTower E ArtinGaloisStruct462 K]
    (hS : Scheme.SchemesCurvesStruct36) (a : ArtinGaloisStruct462) (h : algebraMap ArtinGaloisStruct462 K a ∈ Set.range (algebraMap C.field K)) :
    ∃ c : E, up c = a := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsAlgebraic E (algebraMap ArtinGaloisStruct462 K a) := ((witt_subspace_eq_lem_1524 (E := E)).isAlgebraic a).algebraMap
  rw [← hφ] at h1
  have h2 : IsAlgebraic E φ := (isAlgebraic_algebraMap_iff (algebraMap C.field K).injective).1 h1
  obtain ⟨c, hc⟩ := (hS.IsCombinatoricsGraphIffPred16 E C).1.2 φ h2
  refine ⟨c, (algebraMap ArtinGaloisStruct462 K).injective ?_⟩
  rw [← hφ, ← hc, ← IsScalarTower.algebraMap_apply E ArtinGaloisStruct462 K,
    ← IsScalarTower.algebraMap_apply E C.field K]

end

section
variable (C : SmoothCurve E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E ArtinGaloisStruct462 K]

theorem artin_galois_prop_of_inj_lem_6 (X : Frame ArtinGaloisStruct462 K) {t : C.field} (ht : algebraMap C.field K t = X.x) :
    Transcendental E t := by
  intro halg
  have h1 : IsAlgebraic E (algebraMap C.field K t) := halg.algebraMap
  have h2 : IsAlgebraic ArtinGaloisStruct462 X.x := ht ▸ h1.tower_top ArtinGaloisStruct462
  obtain ⟨c, hc⟩ := schemes_curves_mem_lem_376 h2
  have := X.hD
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem matrix_linear_eq_lem_114 (X : Frame ArtinGaloisStruct462 K) {t : C.field} (ht : algebraMap C.field K t = X.x)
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

theorem submodule_sum_le_lem_8 {n : ℕ} (a : Fin n → E) (v : Fin n → C.field) :
    algebraMap C.field K (∑ j, a j • v j) = ∑ j, up (a j) • algebraMap C.field K (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply E ArtinGaloisStruct462 K,
    ← Algebra.smul_def]

theorem convex_measure_eq_of_matrix_lem {n : ℕ} (v : Fin n → C.field) (φ : C.field)
    (hφ : φ ∈ Submodule.span E (Set.range v)) :
    algebraMap C.field K φ ∈
      Submodule.span ArtinGaloisStruct462 (Set.range fun i => algebraMap C.field K (v i)) := by
  have : Submodule.span E (Set.range v) ≤
      ((Submodule.span ArtinGaloisStruct462 (Set.range fun i => algebraMap C.field K (v i))).restrictScalars
        E).comap
        (IsScalarTower.toAlgHom E C.field K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this hφ

theorem prime_spectrum_ideal_eq_of_fin_place_lem_4 (σ : ArtinGaloisStruct462 →+* ℂ) (v : InfinitePlace E) (h : ∀ a : E, ‖σ (up a)‖ = v a) :
    InfinitePlace.mk (σ.comp (algebraMap E ArtinGaloisStruct462)) = v := by
  ext a
  rw [InfinitePlace.apply]
  exact h a

variable [MatrixLinearNs232 ArtinGaloisStruct462 K]

theorem matrixLinearDef_60 (hS : Scheme.SchemesCurvesStruct36) (h_step_hyp_32752 : Scheme.SchemesCurvesStruct162) (h_eq_hyp_8870 : Scheme.PolynomialRingsNs24) (h_step_hyp_21180 : Scheme.IsSchemesCurvesIffPred38)
    (h_le_hyp_8554 : Scheme.IsFinrankLinIndepSubmoduleIffPred) (coeffSumPolyDef : Scheme.SchemesCurvesStruct124) (h_le_hyp_9524 : IsWittSubspaceEqPred1348)
    (hL : CoreArithmeticNs2200 C (algebraMap C.field K)) (X : Frame ArtinGaloisStruct462 K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    IsInfPlaceMatrixLePred E (Set.range (algebraMap C.field K)) X m h → IsPrimeLePred60 C m h := by
  intro hF n t s γ γ' matrix_linear_mem_lem_1702 hs h_mem_hyp_2074 hinf hfin hunit
  have h_step_hyp_12368 := artin_galois_prop_of_inj_lem_6 C X ht₀
  obtain ⟨d, hdt, h_le_hyp_12744, hreg, -, diff_on_diff_exists_lem_8⟩ := h_step_hyp_32752 E C t₀ h_step_hyp_12368
  have h_mem_hyp_2840 := (hS.IsCombinatoricsGraphIffPred16 E C).1
  have hXD := matrix_linear_eq_lem_114 C X ht₀ d h_le_hyp_12744
  have hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := h_eq_hyp_8870 E C.field h_mem_hyp_2840 K X d hadj hx hXD
  have h_eq_hyp_6034 := h_step_hyp_21180 E C.field h_mem_hyp_2840 K X d hadj hx hXD
  have h_eq_hyp_6586 := h_le_hyp_8554 E C.field h_mem_hyp_2840 K X d hadj hx hXD
  obtain ⟨c, hc0, hc⟩ := coeffSumPolyDef E C m t t₀ hm matrix_linear_mem_lem_1702 h_step_hyp_12368
  have hbij := convex_measure_eq_of_bij_lem C hS h_step_hyp_12368 m
  have hmem : ∀ φ,
      φ • SmoothCurve.power_2 E m (KaehlerDifferential.D E C.field t₀) ∈ C.pluriforms ∅ m ↔
      φ ∈ Submodule.span E (Set.range fun i => s i * c) := by
    intro φ
    rw [← h_mem_hyp_2074, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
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
    rw [Finset.sum_mul, ← submodule_sum_le_lem_8 C a (fun j => s j * c)]
    simp only [smul_mul_assoc]
  have hli : LinearIndependent E fun i => s i * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  refine hF n (fun i => algebraMap C.field K (s i * c)) γ γ'
    ⟨fun i => ⟨_, rfl⟩, ⟨hG.2.2 n _ hli, ?_⟩, fun v => ⟨(hinf v).1, ?_⟩,
      fun v => ⟨(hfin v).1, ?_⟩, hunit⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (h_eq_hyp_6034 m (s i * c)).1
        ((hreg m (s i * c)).1 ((hmem _).2 (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [(h_eq_hyp_6586 m).1, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact convex_measure_eq_of_matrix_lem C _ φ ((hmem φ).1 ((hreg m φ).2 hφ))
  · intro i σ hσ
    have h1 := (hinf v).2 i _ (prime_spectrum_ideal_eq_of_fin_place_lem_4 σ v hσ)
    rw [(hc _).2, ← h_le_hyp_9524 E K C (algebraMap C.field K) hL σ m, ht₀, hsum] at h1
    exact h1
  · intro i v' V hv' hV
    have h1 := (hfin v).2 i
    rw [(hc _).1] at h1
    obtain ⟨c', h_mem_hyp_952, u, hu⟩ := diff_on_diff_exists_lem_8 m _ v.1 h1 (V.comap (algebraMap C.field K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E ArtinGaloisStruct462 K, hV, hv']
      rfl)
    refine ⟨algebraMap C.field K c', h_mem_hyp_952, algebraMap C.field K u, ⟨u, rfl⟩, ?_⟩
    rw [hXD u, ← map_div₀, ← map_pow, ← map_mul, ← hu, hsum]

end

section
variable (C : SmoothCurve E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]

theorem polynomial_rings_prop_of_has_deriv_lem (hS : Scheme.SchemesCurvesStruct36) (h_step_hyp_32752 : Scheme.SchemesCurvesStruct162) (h_eq_hyp_8870 : Scheme.PolynomialRingsNs24) (h_step_hyp_21180 : Scheme.IsSchemesCurvesIffPred38)
    (h_scheme_hyp_54 : Scheme.SchemesCurvesStruct98) (h_le_hyp_9524 : IsWittSubspaceEqPred1348) (hPL : WittSubspaceNs188)
    (hL : CoreArithmeticNs2200 C (algebraMap C.field K)) (X : Frame ArtinGaloisStruct462 K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (h : ℝ) :
    IsPrimeLePred60 C m h → IsInfPlaceMatrixLePred E (Set.range (algebraMap C.field K)) X m h := by
  intro hV N f γ γ' hF
  have h_step_hyp_12368 := artin_galois_prop_of_inj_lem_6 C X ht₀
  obtain ⟨d, hdt, h_le_hyp_12744, hreg, -, -⟩ := h_step_hyp_32752 E C t₀ h_step_hyp_12368
  have h_mem_hyp_2840 := (hS.IsCombinatoricsGraphIffPred16 E C).1
  have hXD := matrix_linear_eq_lem_114 C X ht₀ d h_le_hyp_12744
  have hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := h_eq_hyp_8870 E C.field h_mem_hyp_2840 K X d hadj hx hXD
  have h_eq_hyp_6034 := h_step_hyp_21180 E C.field h_mem_hyp_2840 K X d hadj hx hXD
  choose s hs using hF.mem
  obtain rfl : f = fun j => algebraMap C.field K (s j) := funext fun j => (hs j).symm
  have hbij := convex_measure_eq_of_bij_lem C hS h_step_hyp_12368 m
  have hli : LinearIndependent E s := by
    have h1 : LinearIndependent E (fun j => algebraMap C.field K (s j)) :=
      hF.basis.1.restrict_scalars' E
    exact LinearIndependent.of_comp (IsScalarTower.toAlgHom E C.field K).toLinearMap h1
  refine hV N t₀ s γ γ' h_step_hyp_12368 hli ?_ (fun v => ⟨(hF.inf v).1, ?_⟩) (fun v => ⟨(hF.fin v).1, ?_⟩)
    hF.unit
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hreg m (s i)).2 ((h_eq_hyp_6034 m (s i)).2 (hF.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
    · intro ω hω
      obtain ⟨φ, rfl⟩ := hbij.2 ω
      have hφ : algebraMap C.field K φ ∈ X.R m 0 := (h_eq_hyp_6034 m φ).1 ((hreg m φ).1 hω)
      have h_surj_hyp_32 : φ ∈ Submodule.span E (Set.range s) := by
        by_contra hn
        have h2 := hG.2.2 (N + 1) (Fin.cons φ s) (linearIndependent_finCons.2 ⟨hli, hn⟩)
        rw [Fin.comp_cons] at h2
        exact (linearIndependent_finCons.1 h2).2 (hF.basis.2 ▸ hφ)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 h_surj_hyp_32
      show (∑ i, a i • s i) • _ ∈ _
      rw [Finset.sum_smul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i σ hσ
    let _ : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E ArtinGaloisStruct462 := witt_subspace_eq_lem_1524
    let σ' : ArtinGaloisStruct462 →+* ℂ := (IsAlgClosed.lift (R := E) (S := ArtinGaloisStruct462) (M := ℂ)).toRingHom
    have hσ' : σ'.comp (algebraMap E ArtinGaloisStruct462) = σ := by
      ext a
      exact (IsAlgClosed.lift (R := E) (S := ArtinGaloisStruct462) (M := ℂ)).commutes a
    have h1 := (hF.inf v).2 i σ' (fun a => by
      rw [← hσ, InfinitePlace.apply, ← hσ']
      rfl)
    have h2 := h_le_hyp_9524 E K C (algebraMap C.field K) hL σ' m (∑ j, γ v i j • s j) t₀
    rw [hσ', ht₀, submodule_sum_le_lem_8] at h2
    rw [hS.val_fld_1014, ← h2]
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
    obtain ⟨V, hVl, hVW⟩ := h_scheme_hyp_54 K K' W' (T.fin v) (by rw [RingHom.coe_fieldRange]; exact hadj)
      (hT.fin v) (fun a ha => by
        obtain ⟨c, rfl⟩ := sum_mem_lem_1602 C hS a (RingHom.mem_fieldRange.1 ha)
        have : e.symm ⟨algebraMap ArtinGaloisStruct462 K (up c), ha⟩ = algebraMap E C.field c := by
          rw [RingEquiv.symm_apply_eq]
          apply Subtype.ext
          show algebraMap ArtinGaloisStruct462 K (up c) = _
          rw [he]
          exact (IsScalarTower.algebraMap_apply E ArtinGaloisStruct462 K c).symm.trans
            (IsScalarTower.algebraMap_apply E C.field K c)
        rw [ValuationSubring.mem_comap]
        change e.symm _ ∈ W ↔ _
        rw [this, hW, T.mvpoly_poly_exists_lem_152]
        rfl)
    obtain ⟨c, h_mem_hyp_452, u, ⟨u₀, rfl⟩, hu⟩ := (hF.fin v).2 i (T.fin v) V (T.mvpoly_poly_exists_lem_152 v) hVl
    rw [hXD, ← map_div₀, ← map_pow, ← submodule_sum_le_lem_8] at hu
    have h_step_hyp_33800 : SmoothCurve.power_2 E m ((u₀⁻¹) • KaehlerDifferential.D E C.field u₀) =
        (d u₀ / u₀) ^ m • SmoothCurve.power_2 E m (KaehlerDifferential.D E C.field t₀) := by
      rw [h_le_hyp_12744, smul_smul, schemes_curves_eq_of_scheme_lem_452 C hS h_step_hyp_12368, div_eq_inv_mul]
    by_cases hz : (d u₀ / u₀) ^ m = 0
    · rw [hz, map_zero, mul_zero, map_eq_zero] at hu
      refine ⟨0, W.zero_mem, u₀, ?_⟩
      rw [hu, zero_smul, zero_smul]
    · refine ⟨(∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m, ?_, u₀, ?_⟩
      · have hc : algebraMap C.field K ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m) = c := by
          rw [map_div₀, hu, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 hz), mul_one]
        have h3 := (hVW (e ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m))).1 (by rw [he, hc]; exact h_mem_hyp_452)
        rw [ValuationSubring.mem_comap] at h3
        simpa using h3
      · rw [h_step_hyp_33800, smul_smul, div_mul_cancel₀ _ hz]

end

end SchemesCurvesNs336

theorem SchemesCurvesNs336 : IsCoreArithmeticEqPred2614 := by
  intro h_step_hyp_37912 hPL hS h_step_hyp_32752 h_eq_hyp_8870 h_step_hyp_21180 h_le_hyp_8554 h_scheme_hyp_54 coeffSumPolyDef h_le_hyp_9524 E K _ _ _ _ _ _ C j hL X m h hx hm
  letI : Algebra C.field K := j.toAlgebra
  letI : Algebra E K := ((algebraMap ArtinGaloisStruct462 K).comp (algebraMap E ArtinGaloisStruct462)).toAlgebra
  have : IsScalarTower E ArtinGaloisStruct462 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hL.1 a).symm
  obtain ⟨t₀, ht₀⟩ := hx
  exact ⟨SchemesCurvesNs336.polynomial_rings_prop_of_has_deriv_lem C hS h_step_hyp_32752 h_eq_hyp_8870 h_step_hyp_21180 h_scheme_hyp_54 h_le_hyp_9524 hPL hL X ht₀ m h,
    SchemesCurvesNs336.matrixLinearDef_60 C hS h_step_hyp_32752 h_eq_hyp_8870 h_step_hyp_21180 h_le_hyp_8554 coeffSumPolyDef h_le_hyp_9524 hL X ht₀ m hm h⟩

end Arithmetic2.Parshin.WittSubspaceLawsNs2
