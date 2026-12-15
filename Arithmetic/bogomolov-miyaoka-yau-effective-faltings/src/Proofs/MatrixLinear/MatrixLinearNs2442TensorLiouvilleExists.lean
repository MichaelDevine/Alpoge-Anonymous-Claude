import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs2442

open IntermediateField

theorem tensor_liouville_exists_of_computable_lem {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [FiniteDimensional Ω V] {r : ℕ} (hV : Module.finrank Ω V = r + 1) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (S : Set V) (hS : ⊤ ≤ Submodule.span Ω (insert v₀ S)) :
    ∃ e : Fin r → V, (∀ i, e i ∈ S) ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), c₀ • v₀ + ∑ i, c i • e i = 0 → c₀ = 0 ∧ c = 0 := by
  classical
  obtain ⟨b, hbt, finrank_le_lem_260, h_mem_hyp_2074, hli⟩ := exists_linearIndepOn_extension (v := id)
    (s := {v₀}) (t := insert v₀ S) ((linearIndepOn_singleton_iff Ω).2 hv₀)
    (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  simp only [Set.image_id] at h_mem_hyp_2074
  have h_lin_indep_hyp_58 : LinearIndependent Ω ((↑) : b → V) := hli
  have htop : ⊤ ≤ Submodule.span Ω (Set.range ((↑) : b → V)) := by
    rw [Subtype.range_coe]
    exact hS.trans (Submodule.span_le.2 h_mem_hyp_2074)
  let bas := Module.Basis.mk h_lin_indep_hyp_58 htop
  have : Finite b := Module.Finite.finite_basis bas
  have : Fintype b := Fintype.ofFinite b
  have hcb : Fintype.card b = r + 1 := by
    rw [← hV, Module.finrank_eq_card_basis bas]
  let a : b := ⟨v₀, finrank_le_lem_260 rfl⟩
  have hca : Fintype.card {x : b // x ≠ a} = r := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe a)
    rw [Fintype.card_option, hcb] at h
    omega
  let e' : Fin r ≃ {x : b // x ≠ a} := (Fintype.equivFinOfCardEq hca).symm
  refine ⟨fun i => ((e' i : b) : V), fun i => ?_, fun c₀ c h => ?_⟩
  · rcases hbt (e' i : b).2 with h | h
    · exact absurd (Subtype.ext h) (e' i).2
    · exact h
  · have hf : LinearIndependent Ω
        (fun o : Option (Fin r) => ((Equiv.optionSubtypeNe a (o.map e') : b) : V)) :=
      h_lin_indep_hyp_58.comp _ ((Equiv.optionSubtypeNe a).injective.comp (Option.map_injective e'.injective))
    have h0 := Fintype.linearIndependent_iff.1 hf (fun o => o.elim c₀ c)
      (by simpa [Fintype.sum_option, a] using h)
    exact ⟨h0 none, funext fun i => h0 (some i)⟩

variable {L Ω : Type} [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] {t : Ω}

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem sum_mem_lem_442 {ι : Type} (s : Finset ι) (f : ι → Derivation ℤ Ω Ω) (z : Ω) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem matrix_linear_eq_lem_11454 (hb : CoreArithmeticValuesNs L t) : IsTranscendenceBasis L (fun _ : Unit => t) := by
  have hai : AlgebraicIndependent L (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 hb.trans
  refine hai.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [Set.range_const]
  exact (IntermediateField.isAlgebraic_adjoin_iff_top (F := L) (s := {t}) (S := Ω)).1 hb.alg

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem matrix_linear_eq_lem_13654 (hD : IsDerivSumExistsPred4) (hb : CoreArithmeticValuesNs L t) {D D' : Derivation ℤ Ω Ω}
    (h : ∀ c, D (algebraMap L Ω c) = 0) (h' : ∀ c, D' (algebraMap L Ω c) = 0) (ht : D t = D' t) :
    D = D' := by
  have := hb.char
  exact ((hD L Ω).1 Unit _ (matrix_linear_eq_lem_11454 hb) 0 (fun _ => D t)).unique
    ⟨fun c => by simpa using h c, fun _ => rfl⟩ ⟨fun c => by simpa using h' c, fun _ => ht.symm⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem polynomial_rings_exists_lem_518 (hD : IsDerivSumExistsPred4) (hb : CoreArithmeticValuesNs L t) (δ : Derivation ℤ L L) :
    ∃ D : Derivation ℤ Ω Ω, D t = 0 ∧ ∀ c, D (algebraMap L Ω c) = algebraMap L Ω (δ c) := by
  have := hb.char
  obtain ⟨D, ⟨h1, h2⟩, -⟩ := (hD L Ω).1 Unit _ (matrix_linear_eq_lem_11454 hb)
    ((Algebra.linearMap L Ω).compDer δ) (fun _ => 0)
  exact ⟨D, h2 (), fun c => h1 c⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem matrix_linear_ne_zero_lem_824 (hD : IsDerivSumExistsPred4) (hb : CoreArithmeticValuesNs L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) {x : Ω} (hx : Transcendental L x) :
    d₀ x ≠ 0 := by
  have := hb.char
  intro hx0
  apply hx
  rw [(hD L Ω).2 x]
  intro D hD'
  have hD0 : D = D t • d₀ :=
    matrix_linear_eq_lem_13654 hD hb hD' (fun c => by simp [h0]) (by simp [h1])
  rw [hD0]
  simp [hx0]

variable (L t) in
def IsSubmoduleAbsExistsPred26 (Y : Set Ω) : Set (Y → Ω) :=
  {v | ∃ D : Derivation ℤ Ω Ω, PolynomialRingsChainNs4 D ∧ D t = 0 ∧ (∀ c, ∃ c', D (algebraMap L Ω c) = algebraMap L Ω c') ∧
    v = fun y : Y => D y}

theorem submodule_le_lem_106 (hD : IsDerivSumExistsPred4) (hb : CoreArithmeticValuesNs L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) (Y : Set Ω) (h_finite_hyp_36 : Y.Finite)
    (hY : AlgebraicIndepOn ℂ id Y) :
    ⊤ ≤ Submodule.span Ω (insert (fun y : Y => d₀ y) (IsSubmoduleAbsExistsPred26 L t Y)) := by
  classical
  have := hb.char
  have : Finite Y := h_finite_hyp_36
  have h_le_hyp_8228 : FaithfulSMul ℂ L :=
    (faithfulSMul_iff_algebraMap_injective ℂ L).2 (algebraMap ℂ L).injective
  have h_step_hyp_10254 : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).2 (algebraMap ℂ Ω).injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ L
  have hT := hB.sumElim_comp (matrix_linear_eq_lem_11454 hb)
  set T : Unit ⊕ B → Ω := Sum.elim (fun _ : Unit => t) (algebraMap L Ω ∘ ((↑) : B → L)) with h_step_hyp_60652
  have h_eq_hyp_5204 : (AlgebraicIndependent.matroid ℂ Ω).IsBase (Set.range T) :=
    AlgebraicIndependent.matroid_isBase_iff.2 hT.to_subtype_range
  have h_eq_hyp_438 : (AlgebraicIndependent.matroid ℂ Ω).Indep Y :=
    AlgebraicIndependent.matroid_indep_iff.2 hY
  have mvpoly_poly_submodule_exists_lem_6 : (AlgebraicIndependent.matroid ℂ Ω).Spanning (Y ∪ Set.range T) :=
    h_eq_hyp_5204.spanning.superset Set.subset_union_right (by simp)
  obtain ⟨U, hU, h_eq_hyp_98, h_step_hyp_29072⟩ := h_eq_hyp_438.exists_isBase_subset_spanning mvpoly_poly_submodule_exists_lem_6 Set.subset_union_left
  have h_step_hyp_39754 : IsTranscendenceBasis ℂ ((↑) : U → Ω) := AlgebraicIndependent.matroid_isBase_iff.1 hU
  have hfin : (Set.range T \ U).Finite := by
    rw [← Set.encard_lt_top_iff, h_eq_hyp_5204.encard_sdiff_comm hU]
    refine lt_of_le_of_lt (Set.encard_le_encard fun z hz => ?_) h_finite_hyp_36.encard_lt_top
    rcases h_step_hyp_29072 hz.1 with h | h
    · exact h
    · exact absurd h hz.2
  have hinj : Function.Injective fun b : B => algebraMap L Ω b :=
    (algebraMap L Ω).injective.comp Subtype.val_injective
  have hGf : ((fun b : B => algebraMap L Ω b) ⁻¹' ((Set.range T \ U) ∪ Y)).Finite :=
    (hfin.union h_finite_hyp_36).preimage hinj.injOn
  set G := hGf.toFinset with hG
  have hδ : ∀ b : B, ∃ δ : Derivation ℤ L L, (∀ c : ℂ, δ (algebraMap ℂ L c) = 0) ∧
      ∀ b' : B, δ b' = if b' = b then 1 else 0 := fun b => by
    obtain ⟨δ, ⟨h1, h2⟩, -⟩ := (hD ℂ L).1 B _ hB 0 (fun b' => if b' = b then 1 else 0)
    exact ⟨δ, fun c => by simpa using h1 c, h2⟩
  choose δ prop_fld_1244 hδ1 using hδ
  choose complexAnalyticDef_62 h_step_hyp_24056 hDL using fun b => polynomial_rings_exists_lem_518 hD hb (δ b)
  have h_step_hyp_13850 : ∀ b (c : ℂ), complexAnalyticDef_62 b (algebraMap ℂ Ω c) = 0 := fun b c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, hDL, prop_fld_1244, map_zero]
  have hmem : ∀ b, (fun y : Y => complexAnalyticDef_62 b y) ∈ IsSubmoduleAbsExistsPred26 L t Y :=
    fun b => ⟨complexAnalyticDef_62 b, h_step_hyp_13850 b, h_step_hyp_24056 b, fun c => ⟨δ b c, hDL b c⟩, rfl⟩
  have h_step_hyp_15954 : ∀ c : ℂ, d₀ (algebraMap ℂ Ω c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, h0]
  rw [← (Pi.basisFun Ω Y).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨sumDef_200, rfl⟩
  obtain ⟨E, ⟨h_step_hyp_4904, val_fld_2826⟩, -⟩ :=
    (hD ℂ Ω).1 U _ h_step_hyp_39754 0 (fun z => if (z : Ω) = sumDef_200 then 1 else 0)
  have hrep : E = E t • d₀ + ∑ b ∈ G, E (algebraMap L Ω b) • complexAnalyticDef_62 b := by
    refine ((hD ℂ Ω).1 _ T hT 0 (fun i => E (T i))).unique ⟨h_step_hyp_4904, fun _ => rfl⟩ ⟨fun c => ?_, ?_⟩
    · simp [h_step_hyp_15954, h_step_hyp_13850]
    · rintro (u | b')
      · simp [T, h1, h_step_hyp_24056]
      · simp only [T, Sum.elim_inr, Function.comp_apply, Derivation.add_apply,
          Derivation.smul_apply, sum_mem_lem_442, h0, hDL, hδ1, smul_eq_mul, mul_zero, zero_add]
        simp only [apply_ite (algebraMap L Ω), map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, hG, Set.Finite.mem_toFinset]
        split_ifs with hb'
        · rfl
        · have h_le_hyp_12414 : algebraMap L Ω b' ∈ Set.range T := ⟨Sum.inr b', rfl⟩
          have h_subset_hyp_30 : algebraMap L Ω b' ∈ U := by
            by_contra hn
            exact hb' (Or.inl ⟨h_le_hyp_12414, hn⟩)
          have h_eq_hyp_922 : algebraMap L Ω b' ∉ Y := fun hn => hb' (Or.inr hn)
          have := val_fld_2826 ⟨_, h_subset_hyp_30⟩
          simp only at this
          rw [this]
          split_ifs with h
          · exact absurd (h ▸ sumDef_200.2) h_eq_hyp_922
          · rfl
  have artin_galois_le_lem_3434 : Pi.basisFun Ω Y sumDef_200 = E t • (fun y : Y => d₀ y) +
      ∑ b ∈ G, E (algebraMap L Ω b) • (fun y : Y => complexAnalyticDef_62 b y) := by
    funext y
    have hy := congrArg (fun D : Derivation ℤ Ω Ω => D (y : Ω)) hrep
    simp only [Derivation.add_apply, Derivation.smul_apply, sum_mem_lem_442] at hy
    rw [val_fld_2826 ⟨y, h_eq_hyp_98 y.2⟩] at hy
    simp only [Pi.basisFun_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul] at hy ⊢
    rw [← hy]
    simp only [Subtype.ext_iff]
  rw [artin_galois_le_lem_3434]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (hmem b))))

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs2442

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open MatrixLinearNs2442

theorem matrix_linear_eq_lem_1768 : IsPolynomialRingsEqPred208 := by
  unfold IsPolynomialRingsEqPred208 SumStruct154
  rintro hD L Ω _ _ _ _ _ _ t hb K r hK ⟨x, hxK, h_step_hyp_16180⟩
  classical
  have := hb.char
  obtain ⟨d₀, ⟨h0, h1⟩, -⟩ := (hD L Ω).1 Unit _ (matrix_linear_eq_lem_11454 hb) 0 (fun _ => 1)
  replace h0 : ∀ c, d₀ (algebraMap L Ω c) = 0 := fun c => by simpa using h0 c
  replace h1 : d₀ t = 1 := h1 ()
  let schemesCurvesDef_372 : K := ⟨x, hxK⟩
  have h_step_hyp_46090 : Transcendental ℂ schemesCurvesDef_372 := fun h =>
    h_step_hyp_16180 ((h.algHom K.val).extendScalars (algebraMap ℂ L).injective)
  obtain ⟨u, hxu, hu⟩ := exists_isTranscendenceBasis_superset (R := ℂ) (A := K) (s := {schemesCurvesDef_372})
    (by rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]; exact h_step_hyp_46090)
  have hcard : Cardinal.mk u = (r + 1 : ℕ) := hu.cardinalMk_eq_trdeg.trans hK
  have h_finite_hyp_180 : u.Finite := Cardinal.mk_lt_aleph0_iff.1 (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
  have : Fintype u := h_finite_hyp_180.fintype
  have hcu : Fintype.card u = r + 1 := by
    have := Cardinal.mk_fintype u
    exact_mod_cast this.symm.trans hcard
  set Y : Set Ω := (Subtype.val : K → Ω) '' u with h_step_hyp_54166
  have hY : AlgebraicIndepOn ℂ id Y :=
    (hu.1.map' (f := K.val) Subtype.val_injective).image
  have h_finite_hyp_36 : Y.Finite := h_finite_hyp_180.image _
  have : Fintype Y := h_finite_hyp_36.fintype
  have hV : Module.finrank Ω (Y → Ω) = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card,
      ← Fintype.card_congr (Equiv.Set.image _ u Subtype.val_injective), hcu]
  have h_step_hyp_23250 : x ∈ Y := ⟨schemesCurvesDef_372, hxu rfl, rfl⟩
  have h_step_hyp_14068 : (fun y : Y => d₀ y) ≠ 0 := fun h =>
    matrix_linear_ne_zero_lem_824 hD hb h1 h0 h_step_hyp_16180 (congrFun h ⟨x, h_step_hyp_23250⟩)
  obtain ⟨e, he, hind⟩ := tensor_liouville_exists_of_computable_lem hV _ h_step_hyp_14068 (IsSubmoduleAbsExistsPred26 L t Y) (submodule_le_lem_106 hD hb h1 h0 Y h_finite_hyp_36 hY)
  simp only [IsSubmoduleAbsExistsPred26, Set.mem_ofPred_eq] at he
  choose D h_step_hyp_44914 h_step_hyp_24056 hDL h_step_hyp_47186 using he
  refine ⟨d₀, D, ⟨h1, h0⟩, fun i => ⟨h_step_hyp_44914 i, h_step_hyp_24056 i, hDL i⟩, fun c₀ c hc => hind c₀ c ?_⟩
  funext y
  obtain ⟨w, -, hw⟩ := y.2
  have := hc y (hw ▸ w.2)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, h_step_hyp_47186, smul_eq_mul, Pi.zero_apply]
  exact this

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
