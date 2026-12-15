import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace ArtinGaloisNs1302

open Polynomial IntermediateField

def generic {F : Type} [Field F] (σ : F →+* ℂ) : Set ℂ :=
  {z | ∀ p : F[X], p.eval₂ σ z = 0 → p = 0}

theorem measurable_prop_lem_8 {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) :
    MeasurableSet (generic σ) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable F[X] := Polynomial.toFinsupp_injective.countable
  have h : (generic σ)ᶜ = ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    ext z
    simp only [generic, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      IsRoot.def, eval_map]
    constructor
    · rintro ⟨p, hp, coeff_ne_zero_of_val_lem⟩
      exact ⟨⟨p, coeff_ne_zero_of_val_lem⟩, hp⟩
    · rintro ⟨⟨p, coeff_ne_zero_of_val_lem⟩, hp⟩
      exact ⟨p, hp, coeff_ne_zero_of_val_lem⟩
  rw [← compl_compl (generic σ), h]
  refine MeasurableSet.compl (Set.Countable.measurableSet ?_)
  refine Set.countable_iUnion fun p => (Polynomial.finite_setOfPred_isRoot ?_).countable
  exact (Polynomial.map_ne_zero_iff σ.injective).2 p.2

theorem artin_galois_mem_lem_896 {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ}
    (χ : AbelianHeightsNs2 K σ) {t : K} (ht : Transcendental F t) : χ.1 t ∈ generic σ := by
  intro p hp
  by_contra coeff_ne_zero_of_val_lem
  apply ht
  refine ⟨p, coeff_ne_zero_of_val_lem, ?_⟩
  have h : χ.1 (aeval t p) = p.eval₂ σ (χ.1 t) := by
    rw [aeval_def, hom_eval₂, χ.2]
  rw [hp] at h
  exact (injective_iff_map_eq_zero χ.1).1 χ.1.injective _ h

theorem artin_galois_eq_lem_10046 {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {t y : K}
    (h_step_hyp_46168 : IntermediateField.adjoin F {t, y} = ⊤) {χ χ' : AbelianHeightsNs2 K σ}
    (ht : χ.1 t = χ'.1 t) (hy : χ.1 y = χ'.1 y) : χ = χ' := by
  let S : IntermediateField F K := (RingHom.eqLocusField χ.1 χ'.1).toIntermediateField
    fun x => by
      show χ.1 (algebraMap F K x) = χ'.1 (algebraMap F K x)
      rw [← RingHom.comp_apply, χ.2, ← RingHom.comp_apply, χ'.2]
  have hS : IntermediateField.adjoin F {t, y} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ht
    · exact hy
  apply Subtype.ext
  ext x
  have hx : x ∈ S := hS (h_step_hyp_46168 ▸ IntermediateField.mem_top)
  exact hx

theorem artin_galois_eq_lem_7100 (hB : MatrixLinearNs118) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (σ : F →+* ℂ) {t y u s d matrix_exists_lem_224 core_arithmetic_eq_lem_10620 : K} (ht : Transcendental F t)
    (h_step_hyp_46168 : IntermediateField.adjoin F {t, y} = ⊤) (hd : d ≠ 0)
    (hu : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (hy : KaehlerDifferential.D F K y = matrix_exists_lem_224 • KaehlerDifferential.D F K t)
    (hs : KaehlerDifferential.D F K s = core_arithmetic_eq_lem_10620 • KaehlerDifferential.D F K t)
    (χ₀ : AbelianHeightsNs2 K σ) :
    ∃ (U V : Set ℂ) (polynomial_rings_eq_lem_7266 matrixLinearDef_580 fs : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧
      ContinuousOn polynomial_rings_eq_lem_7266 U ∧ DifferentiableOn ℂ matrixLinearDef_580 U ∧ ContinuousOn fs U ∧ Set.InjOn matrixLinearDef_580 U ∧
      (∀ χ : AbelianHeightsNs2 K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 y = polynomial_rings_eq_lem_7266 (χ.1 t) ∧
        χ.1 u = matrixLinearDef_580 (χ.1 t) ∧ χ.1 d = deriv matrixLinearDef_580 (χ.1 t) ∧ χ.1 s = fs (χ.1 t)) ∧
      ∀ z ∈ U, z ∈ generic σ → ∃ χ : AbelianHeightsNs2 K σ, χ.1 t = z ∧ χ.1 y ∈ V := by
  obtain ⟨PolynomialRingsNs994, PolynomialRingsNs1990, f1, val_fld_4958, hV1, core_arithmetic_eq_lem_1284, hy1, hf1, h1, e1⟩ := hB F K hK σ t y y matrix_exists_lem_224 χ₀ ht h_step_hyp_46168 hy
  obtain ⟨PolynomialRingsNs2000, MatrixLinearNs1474, f2, polynomial_rings_le_lem_644, hV2, polynomial_rings_eq_lem_2624, hy2, hf2, h2, -⟩ := hB F K hK σ t y u d χ₀ ht h_step_hyp_46168 hu
  obtain ⟨PolynomialRingsNs1746, AbelianHeightsNs94, linear_recurrence_eq_lem_228, h_lt_hyp_20, hV3, polynomial_rings_le_lem_24, h_eq_hyp_7082, h_step_hyp_44570, h3, -⟩ := hB F K hK σ t y s core_arithmetic_eq_lem_10620 χ₀ ht h_step_hyp_46168 hs
  have core_arithmetic_exists_lem_828 : deriv f2 (χ₀.1 t) ≠ 0 := by
    rw [← (h2 χ₀ polynomial_rings_eq_lem_2624 hy2).2]
    exact (map_ne_zero_iff _ χ₀.1.injective).2 hd
  have hstrict := (hf2.analyticAt (polynomial_rings_le_lem_644.mem_nhds polynomial_rings_eq_lem_2624)).hasStrictDerivAt
  obtain ⟨W, h_step_hyp_38166, h_eq_hyp_8942, h_prod_eq_hyp_8⟩ := mem_nhds_iff.1 (hstrict.eventually_left_inverse core_arithmetic_exists_lem_828)
  have hV : IsOpen (PolynomialRingsNs1990 ∩ MatrixLinearNs1474 ∩ AbelianHeightsNs94) := (hV1.inter hV2).inter hV3
  have hUo : IsOpen (PolynomialRingsNs994 ∩ f1 ⁻¹' (PolynomialRingsNs1990 ∩ MatrixLinearNs1474 ∩ AbelianHeightsNs94) ∩ PolynomialRingsNs2000 ∩ PolynomialRingsNs1746 ∩ W) :=
    (((hf1.continuousOn.isOpen_inter_preimage val_fld_4958 hV).inter polynomial_rings_le_lem_644).inter h_lt_hyp_20).inter h_eq_hyp_8942
  have h_step_hyp_38326 : f1 (χ₀.1 t) = χ₀.1 y := (h1 χ₀ core_arithmetic_eq_lem_1284 hy1).1.symm
  refine ⟨PolynomialRingsNs994 ∩ f1 ⁻¹' (PolynomialRingsNs1990 ∩ MatrixLinearNs1474 ∩ AbelianHeightsNs94) ∩ PolynomialRingsNs2000 ∩ PolynomialRingsNs1746 ∩ W, PolynomialRingsNs1990 ∩ MatrixLinearNs1474 ∩ AbelianHeightsNs94, f1, f2, linear_recurrence_eq_lem_228, hUo, hV,
    ⟨⟨⟨⟨core_arithmetic_eq_lem_1284, ?_⟩, polynomial_rings_eq_lem_2624⟩, polynomial_rings_le_lem_24⟩, h_prod_eq_hyp_8⟩, ⟨⟨hy1, hy2⟩, h_eq_hyp_7082⟩,
    hf1.continuousOn.mono fun z hz => hz.1.1.1.1, hf2.mono fun z hz => hz.1.1.2,
    h_step_hyp_44570.continuousOn.mono fun z hz => hz.1.2, ?_, ?_, ?_⟩
  · show f1 (χ₀.1 t) ∈ PolynomialRingsNs1990 ∩ MatrixLinearNs1474 ∩ AbelianHeightsNs94
    rw [h_step_hyp_38326]
    exact ⟨⟨hy1, hy2⟩, h_eq_hyp_7082⟩
  · intro a ha b hb hab
    have hA : hstrict.localInverse f2 _ _ core_arithmetic_exists_lem_828 (f2 a) = a := h_step_hyp_38166 ha.2
    have hB' : hstrict.localInverse f2 _ _ core_arithmetic_exists_lem_828 (f2 b) = b := h_step_hyp_38166 hb.2
    rw [← hA, hab, hB']
  · intro χ h_ne_zero_hyp_686 h_step_hyp_14052
    exact ⟨(h1 χ h_ne_zero_hyp_686.1.1.1.1 h_step_hyp_14052.1.1).1, (h2 χ h_ne_zero_hyp_686.1.1.2 h_step_hyp_14052.1.2).1,
      (h2 χ h_ne_zero_hyp_686.1.1.2 h_step_hyp_14052.1.2).2, (h3 χ h_ne_zero_hyp_686.1.2 h_step_hyp_14052.2).1⟩
  · intro z hz hg
    obtain ⟨χ, h_ne_zero_hyp_686, h_step_hyp_14052⟩ := e1 z hz.1.1.1.1 hg
    refine ⟨χ, h_ne_zero_hyp_686, ?_⟩
    have : χ.1 y = f1 z := by
      rw [← h_ne_zero_hyp_686]
      exact (h1 χ (h_ne_zero_hyp_686 ▸ hz.1.1.1.1) h_step_hyp_14052).1
    rw [this]
    exact hz.1.1.1.2

end ArtinGaloisNs1302

theorem ArtinGaloisNs1302 : IsCoreArithmeticEqPred2302 := by
  intro G hB F K _ _ _ _ hK σ t u s d ht hd hu
  classical
  obtain ⟨hfin, -, hbij⟩ := G.val_fld_3932 F K hK.1
  have := hfin t ht
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F (IntermediateField.adjoin F {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin F {t}) K
  have h_step_hyp_46168 : IntermediateField.adjoin F {t, y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, hy, IntermediateField.restrictScalars_top]
  have hsep := hbij t ⟨ht, inferInstance⟩
  obtain ⟨matrix_exists_lem_224, hdy⟩ := hsep.2 (KaehlerDifferential.D F K y)
  obtain ⟨core_arithmetic_eq_lem_10620, hds⟩ := hsep.2 (KaehlerDifferential.D F K s)
  choose U V polynomial_rings_eq_lem_7266 matrixLinearDef_580 fs hUo hVo htU hyV hfy hfu matrix_eq_lem_1888 hinj zmodDef_48 hex using
    fun χ₀ => ArtinGaloisNs1302.artin_galois_eq_lem_7100 hB hK σ ht h_step_hyp_46168 hd hu hdy.symm hds.symm χ₀
  by_cases hE : IsEmpty (AbelianHeightsNs2 K σ)
  · refine ⟨fun _ => ∅, fun _ => id, fun _ => id, fun _ => id,
      { toFun := fun χ => hE.elim χ, invFun := fun x => (Set.notMem_empty _ x.2.2).elim,
        left_inv := fun χ => hE.elim χ, right_inv := fun x => (Set.notMem_empty _ x.2.2).elim },
      fun n => ⟨MeasurableSet.empty, Set.injOn_empty _, continuousOn_empty _,
        continuousOn_empty _, fun z hz => (Set.notMem_empty _ hz).elim⟩, fun χ => hE.elim χ⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨T, h_mem_hyp_1064, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ₀ => U χ₀ ×ˢ V χ₀)
    fun χ₀ => (hUo χ₀).prod (hVo χ₀)
  have hcov : ∀ χ : AbelianHeightsNs2 K σ, ∃ χ₀ ∈ T, χ.1 t ∈ U χ₀ ∧ χ.1 y ∈ V χ₀ := by
    intro χ
    have h : (χ.1 t, χ.1 y) ∈ ⋃ χ₀, U χ₀ ×ˢ V χ₀ := Set.mem_iUnion.2 ⟨χ, htU χ, hyV χ⟩
    rw [← hTU] at h
    obtain ⟨i, h_mem_hyp_4128, hi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, h_mem_hyp_4128, hi.1, hi.2⟩
  have h_ne_zero_hyp_318 : T.Nonempty := by
    obtain ⟨χ⟩ := hE
    obtain ⟨χ₀, h, -⟩ := hcov χ
    exact ⟨χ₀, h⟩
  obtain ⟨g, hg⟩ := h_mem_hyp_1064.exists_eq_range h_ne_zero_hyp_318
  have hcov' : ∀ χ : AbelianHeightsNs2 K σ, ∃ n, χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := by
    intro χ
    obtain ⟨χ₀, hT, h⟩ := hcov χ
    rw [hg] at hT
    obtain ⟨n, rfl⟩ := hT
    exact ⟨n, h⟩
  let M : ℕ → Set ℂ := fun n => {z | z ∈ U (g n) ∧ z ∈ ArtinGaloisNs1302.generic σ ∧
    ∀ k < n, ¬ (z ∈ U (g k) ∧ polynomial_rings_eq_lem_7266 (g n) z ∈ V (g k))}
  have hmem : ∀ χ : AbelianHeightsNs2 K σ, χ.1 t ∈ M (Nat.find (hcov' χ)) := by
    intro χ
    have sp := Nat.find_spec (hcov' χ)
    refine ⟨sp.1, ArtinGaloisNs1302.artin_galois_mem_lem_896 χ ht,
      fun k hk h => Nat.find_min (hcov' χ) hk ⟨h.1, ?_⟩⟩
    rw [(zmodDef_48 _ χ sp.1 sp.2).1]
    exact h.2
  let e : AbelianHeightsNs2 K σ ≃ Σ n, M n :=
    { toFun := fun χ => ⟨Nat.find (hcov' χ), χ.1 t, hmem χ⟩
      invFun := fun x => Classical.choose (hex (g x.1) x.2.1 x.2.2.1 x.2.2.2.1)
      left_inv := by
        intro χ
        have sp := Nat.find_spec (hcov' χ)
        have hc := Classical.choose_spec
          (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)
        refine ArtinGaloisNs1302.artin_galois_eq_lem_10046 h_step_hyp_46168 hc.1 ?_
        have ht' : (Classical.choose
            (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)).1 t ∈
            U (g (Nat.find (hcov' χ))) := by
          rw [hc.1]
          exact sp.1
        rw [(zmodDef_48 _ _ ht' hc.2).1, hc.1, ← (zmodDef_48 _ χ sp.1 sp.2).1]
      right_inv := by
        rintro ⟨n, z, hz⟩
        have hc := Classical.choose_spec (hex (g n) z hz.1 hz.2.1)
        set χ := Classical.choose (hex (g n) z hz.1 hz.2.1)
        have hP : χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := ⟨by rw [hc.1]; exact hz.1, hc.2⟩
        have h_eq_hyp_6100 : Nat.find (hcov' χ) = n := by
          refine le_antisymm (Nat.find_min' _ hP) ?_
          by_contra hle
          have hlt := not_le.1 hle
          have sp := Nat.find_spec (hcov' χ)
          refine hz.2.2 _ hlt ⟨by rw [← hc.1]; exact sp.1, ?_⟩
          rw [← hc.1, ← (zmodDef_48 _ χ hP.1 hP.2).1]
          exact sp.2
        exact Sigma.subtype_ext h_eq_hyp_6100 hc.1 }
  refine ⟨M, fun n => matrixLinearDef_580 (g n), fun n => deriv (matrixLinearDef_580 (g n)), fun n => fs (g n), e, ?_, ?_⟩
  · intro n
    have hM : M n = U (g n) ∩ ArtinGaloisNs1302.generic σ ∩
        ⋂ k, ⋂ (_ : k < n), (U (g n) ∩ U (g k) ∩ polynomial_rings_eq_lem_7266 (g n) ⁻¹' V (g k))ᶜ := by
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k hk h => c k hk ⟨h.1.2, h.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k hk h => c k hk ⟨⟨a, h.1⟩, h.2⟩⟩⟩
    refine ⟨?_, (hinj (g n)).mono fun z hz => hz.1, (matrix_eq_lem_1888 (g n)).mono fun z hz => hz.1,
      ((hfu (g n)).deriv (hUo (g n))).continuousOn.mono fun z hz => hz.1,
      fun z hz => ((hfu (g n)).differentiableAt ((hUo (g n)).mem_nhds hz.1)).hasDerivAt⟩
    rw [hM]
    refine ((hUo _).measurableSet.inter (ArtinGaloisNs1302.measurable_prop_lem_8 σ)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_)
    exact (((hfy _).mono Set.inter_subset_left).isOpen_inter_preimage
      ((hUo _).inter (hUo _)) (hVo _)).measurableSet
  · intro χ
    have sp := Nat.find_spec (hcov' χ)
    exact ⟨rfl, (zmodDef_48 _ χ sp.1 sp.2).2⟩

end Arithmetic2.SmoothCurve
